#!/usr/bin/env node
"use strict";

// Drives the built course in a real browser, the way a learner would.
//
//   node scripts/js/test-course.js --playwright=<dir of playwright-core>
//        [--page=docs/formal-verification-skill-tree.html]
//        [--chrome=<path to a Chromium binary>]
//        [--shots=<dir for screenshots>]
//
// It masters all the skills from the ground up: for a quiz it clicks the right
// options, for a live proof it types the solution into the editor and runs the
// prover that is compiled into the page. Then it pokes at the rest: doctored
// certificates, integer targets, tasks that must not be sidestepped, wrong
// answers, locked skills, the theme, saved progress, narrow screens, and
// every frame of every picture.
//
// Run scripts/js/build-course.js first. It writes the page, and next to it
// course/build/checks.json: how each skill is mastered.

const fs = require("node:fs");
const path = require("node:path");
const { pathToFileURL } = require("node:url");

const root = path.resolve(__dirname, "..", "..");

const args = Object.fromEntries(
    process.argv
        .slice(2)
        .filter((arg) => arg.startsWith("--"))
        .map((arg) => {
            const [name, ...value] = arg.slice(2).split("=");
            return [name, value.length > 0 ? value.join("=") : "true"];
        }),
);

const pageFile = path.resolve(root, args.page || "docs/formal-verification-skill-tree.html");
const shots = args.shots ? path.resolve(root, args.shots) : null;
const checks = JSON.parse(fs.readFileSync(path.join(root, "course", "build", "checks.json"), "utf8"));

const loadPlaywright = () => {
    const candidates = [args.playwright, "playwright-core", "playwright"].filter(Boolean);

    for (const candidate of candidates) {
        try {
            return require(candidate);
        } catch (_) {
            // try the next one
        }
    }

    console.error("No Playwright found. Pass --playwright=<directory of playwright-core>.");
    process.exit(2);
};

// ------------------------------------------------------------------ reporting

const failures = [];
let passed = 0;

const expect = (condition, what) => {
    if (condition) {
        passed += 1;
    } else {
        failures.push(what);
        console.error(`  ✗ ${what}`);
    }
};

const section = (title) => console.log(`\n${title}`);

// The page redraws on the next animation frame, so what a click changes is
// read by polling: keep reading until it is right or time runs out.
const eventually = async (read, isRight, what) => {
    const deadline = Date.now() + 8000;
    let seen = await read();

    while (!isRight(seen) && Date.now() < deadline) {
        await new Promise((resolve) => setTimeout(resolve, 40));
        seen = await read();
    }

    expect(isRight(seen), `${what} (saw: ${String(seen).slice(0, 160)})`);

    return seen;
};

// -------------------------------------------------------------------- helpers

const url = (slug) => pathToFileURL(pageFile).href + (slug ? `#${slug}` : "");

const labOf = (page, id) => page.locator(`section.lab:has(#editor-${id})`);

const progress = async (page) => (await page.locator(".progress-count").innerText()).replace(/\s+/g, " ").trim();

const open = async (page, slug, title) => {
    await page.evaluate((hash) => {
        window.location.hash = hash;
    }, slug);
    await page.waitForFunction((wanted) => document.querySelector(".lesson h1")?.textContent === wanted, title, { timeout: 15000 });
};

const settle = async (page, skill) => {
    for (const lab of skill.labs.filter((lab) => lab.auto)) {
        await labOf(page, lab.id).locator(".lab-report").first().waitFor({ timeout: 60000 });
    }
};

const shoot = async (page, name) => {
    if (shots) {
        fs.mkdirSync(shots, { recursive: true });
        // From the top, so the bar that sticks to the top of the window is
        // drawn at the top of the picture and covers nothing.
        await page.evaluate(() => window.scrollTo(0, 0));
        await page.screenshot({ path: path.join(shots, `${name}.png`), fullPage: true });
    }
};

const answer = async (page, skill) => {
    for (const [index, right] of skill.answers.entries()) {
        const question = page.locator(".check .question").nth(index);

        for (const option of right) {
            await question.locator(".option").nth(option).click();
        }

        if (right.length > 1) {
            await question.locator(".button-primary").click();
        }

        await question.locator(".lab-passed").waitFor({ timeout: 5000 });
        expect((await question.locator(".option-good").count()) === right.length, `${skill.title}, question ${index + 1}: exactly the right options are marked as right`);
        expect((await question.locator(".option-bad").count()) === 0, `${skill.title}, question ${index + 1}: nothing is marked wrong after a right answer`);
    }
};

// A table that is wider than the page hides its last column behind a scroll.
const clipped = (page) =>
    page.evaluate(() => [...document.querySelectorAll(".compare-scroll")].filter((box) => box.scrollWidth > box.clientWidth + 1).length);

// What is wrong with the frame a picture is showing, measured the way the
// browser drew it: a label that runs off the canvas, two labels on top of
// each other, a label that straddles the edge of a block.
const blemishes = (figure) => {
    const canvas = figure.querySelector("svg.fig-canvas");
    const frame = canvas.getBoundingClientRect();
    const short = (text) => text.replace(/\s+/g, " ").trim().slice(0, 28);

    const labels = [...canvas.querySelectorAll("text")]
        .filter((label) => label.textContent.trim() !== "")
        .map((label) => ({ text: short(label.textContent), box: label.getBoundingClientRect() }));

    // The highlighter is a block that is meant to cover part of a label.
    const blocks = [...canvas.querySelectorAll(".fig-box")]
        .filter((block) => !block.closest(".tone-yellow"))
        .map((block) => block.getBoundingClientRect());

    const shared = (a, b) => ({
        across: Math.min(a.right, b.right) - Math.max(a.left, b.left),
        down: Math.min(a.bottom, b.bottom) - Math.max(a.top, b.top),
    });

    const offCanvas = labels
        .filter(({ box }) => box.left < frame.left - 1 || box.right > frame.right + 1 || box.top < frame.top - 1 || box.bottom > frame.bottom + 1)
        .map(({ text }) => `"${text}" runs off the canvas`);

    // The same words in the same place are one label to the eye. A picture
    // does that on purpose, so that in the next frame one copy can travel
    // away and the other stay behind.
    const twin = (first, second) =>
        first.text === second.text && ["left", "top", "right", "bottom"].every((side) => Math.abs(first.box[side] - second.box[side]) < 1);

    const collisions = labels.flatMap((first, index) =>
        labels
            .slice(index + 1)
            .filter((second) => {
                const { across, down } = shared(first.box, second.box);

                return across > 2 && down > 4 && !twin(first, second);
            })
            .map((second) => `"${first.text}" and "${second.text}" overlap`),
    );

    const straddles = labels.flatMap(({ text, box }) =>
        blocks
            .filter((block) => {
                const { across, down } = shared(box, block);
                const inside = box.left >= block.left - 1 && box.right <= block.right + 1 && box.top >= block.top - 1 && box.bottom <= block.bottom + 1;

                return across > 3 && down > 3 && !inside;
            })
            .map(() => `"${text}" straddles the edge of a block`),
    );

    const undrawn = frame.width < 200 || frame.height < 40 ? ["the canvas is not drawn"] : [];

    return [...undrawn, ...offCanvas, ...collisions, ...straddles];
};

// Highlighter is see-through: the words under a stroke of it are still there
// to read. Nothing in the page's structure says whether they are, so this
// looks at the pixels: a patch of highlighter over a label that comes out as
// one flat colour has covered the label up.
const covered = async (page, box) => {
    const patches = await box.evaluate((figure) => {
        figure.scrollIntoView({ block: "center" });

        const canvas = figure.querySelector("svg.fig-canvas");
        const labels = [...canvas.querySelectorAll("text")]
            .filter((label) => label.textContent.trim() !== "")
            .map((label) => ({ text: label.textContent.replace(/\s+/g, " ").trim().slice(0, 28), box: label.getBoundingClientRect() }));
        const strokes = [...canvas.querySelectorAll(".tone-yellow.look-solid > .fig-box")].map((stroke) => stroke.getBoundingClientRect());

        return {
            strokes: strokes.length,
            over: strokes.flatMap((stroke) =>
                labels
                    .map(({ text, box }) => {
                        const left = Math.max(stroke.left, box.left);
                        const top = Math.max(stroke.top, box.top);

                        return { text, x: left + 2, y: top + 2, width: Math.min(stroke.right, box.right) - left - 4, height: Math.min(stroke.bottom, box.bottom) - top - 4 };
                    })
                    .filter((patch) => patch.width > 10 && patch.height > 6),
            ),
        };
    });

    const hidden = [];

    for (const { text, ...clip } of patches.over) {
        const picture = await page.screenshot({ clip });
        const inked = await page.evaluate(async (data) => {
            const image = new Image();

            image.src = `data:image/png;base64,${data}`;
            await image.decode();

            const sheet = document.createElement("canvas");

            sheet.width = image.width;
            sheet.height = image.height;

            const pen = sheet.getContext("2d");

            pen.drawImage(image, 0, 0);

            const dots = pen.getImageData(0, 0, sheet.width, sheet.height).data;
            const shade = (at) => [dots[at] >> 4, dots[at + 1] >> 4, dots[at + 2] >> 4];
            const counts = new Map();

            for (let at = 0; at < dots.length; at += 4) {
                const key = shade(at).join(",");

                counts.set(key, (counts.get(key) || 0) + 1);
            }

            // The commonest colour is the highlighter itself. Ink is whatever is far from it.
            const paper = [...counts.entries()].sort((first, second) => second[1] - first[1])[0][0].split(",").map(Number);
            let ink = 0;

            for (let at = 0; at < dots.length; at += 4) {
                if (shade(at).some((level, channel) => Math.abs(level - paper[channel]) > 4)) {
                    ink += 1;
                }
            }

            return ink / (dots.length / 4);
        }, picture.toString("base64"));

        if (inked < 0.03) {
            hidden.push(`the highlighter covers up "${text}"`);
        }
    }

    return { strokes: patches.strokes, read: patches.over.length, hidden };
};

// Code the course wrote has to fit its editor: a line that runs off the edge
// is a line the learner has to scroll sideways to read.
const cramped = (page) =>
    page.evaluate(() =>
        [...document.querySelectorAll(".editor")]
            .filter((editor) => editor.scrollWidth > editor.clientWidth + 1)
            .map((editor) => editor.querySelector("textarea").id),
    );

const solve = async (page, skill) => {
    const lab = labOf(page, skill.lab);

    expect((await lab.locator(".lab-passed").count()) === 0, `${skill.title}: the starting code must not pass`);

    await page.fill(`#editor-${skill.lab}`, skill.solution);
    await lab.locator(".lab-actions .button-primary").click();
    await lab.locator(".lab-verdict.lab-passed").waitFor({ timeout: 60000 });
};

const fresh = async (browser, viewport) => {
    const context = await browser.newContext({ viewport: viewport || { width: 1440, height: 900 } });
    const page = await context.newPage();
    const noise = [];

    page.on("pageerror", (error) => noise.push(`page error: ${error.message}`));
    page.on("console", (message) => {
        if (message.type() === "error") {
            noise.push(`console error: ${message.text()}`);
        }
    });

    await page.goto(url(""), { waitUntil: "load" });
    await page.locator(".progress-count").waitFor();

    return { context, page, noise };
};

// ------------------------------------------------------------------ scenarios

const climb = async (browser) => {
    section("Climbing the whole tree");

    const { context, page, noise } = await fresh(browser);
    const order = [...checks].sort((a, b) => a.row - b.row);
    const total = order.length;
    const done = new Set();

    expect((await progress(page)) === `0 / ${total}`, `a new learner starts at 0 / ${total}`);
    expect((await page.locator(".card").count()) === total, `the tree shows all ${total} skills`);
    expect((await page.locator(".card.status-ready").count()) === order.filter((skill) => skill.needs.length === 0).length, "only the ground-level skills are ready at the start");
    await shoot(page, "00-home-start");

    // The tree is what the page is for: it starts on the first screen, and one click brings it to the top.
    expect(await page.evaluate(() => document.getElementById("tree").getBoundingClientRect().top < window.innerHeight), "the tree should start on the first screen of the home page");
    await page.locator(".hero button", { hasText: "See the skill tree" }).click();
    await eventually(
        () => page.evaluate(() => Math.round(document.getElementById("tree").getBoundingClientRect().top)),
        (top) => top > 30 && top < 90,
        "the button under the title should bring the tree to the top of the window",
    );

    for (const [index, skill] of order.entries()) {
        const started = Date.now();

        expect(
            skill.needs.every((need) => done.has(need)),
            `${skill.title}: reached before everything it stands on`,
        );

        await open(page, skill.slug, skill.title);
        await settle(page, skill);

        expect((await page.locator(".stands-on-warning").count()) === 0, `${skill.title}: shown as locked although its prerequisites are mastered`);
        expect((await page.locator(".finish-done").count()) === 0, `${skill.title}: mastered before its check was done`);
        expect((await cramped(page)).length === 0, `${skill.title}: starting code runs off the edge of ${(await cramped(page)).join(", ")}`);

        if (skill.lab) {
            await solve(page, skill);
        }

        if (skill.lab && skill.answers) {
            expect((await page.locator(".finish-done").count()) === 0, `${skill.title}: mastered by its proof alone, before its questions were answered`);
        }

        if (skill.answers) {
            await answer(page, skill);
        }

        await page.locator(".finish-done").waitFor({ timeout: 5000 });
        done.add(skill.slug);
        expect((await cramped(page)).length === 0, `${skill.title}: the solution runs off the edge of ${(await cramped(page)).join(", ")}`);

        await eventually(() => progress(page), (text) => text === `${index + 1} / ${total}`, `${skill.title}: progress should read ${index + 1} / ${total}`);
        await shoot(page, `${String(index + 1).padStart(2, "0")}-${skill.slug}`);
        const kind = skill.lab && skill.answers ? "live proof and quiz" : skill.answers ? "quiz" : "live proof";

        console.log(`  ✓ ${skill.title} (${kind}, ${Date.now() - started} ms)`);
    }

    await page.reload({ waitUntil: "load" });
    await page.locator(".progress-count").waitFor();
    expect((await progress(page)) === `${total} / ${total}`, "progress survives a reload");

    await page.evaluate(() => {
        window.location.hash = "";
    });
    await page.locator(".card").first().waitFor();
    expect((await page.locator(".card.status-mastered").count()) === total, "every card on the tree is mastered at the end");
    await shoot(page, "99-home-finished");

    await page.locator("button.link", { hasText: "Start over" }).click();
    await eventually(() => progress(page), (text) => text === `0 / ${total}`, "Start over clears the progress");
    await eventually(() => page.locator(".card.status-mastered").count(), (count) => count === 0, "Start over leaves no card mastered");

    expect(noise.length === 0, `the page logged errors: ${noise.slice(0, 3).join(" | ")}`);
    await context.close();
};

const tampering = async (browser) => {
    section("Doctored certificates");

    const { context, page, noise } = await fresh(browser);
    const skill = checks.find((entry) => entry.slug === "replaying-a-proof");

    await open(page, skill.slug, skill.title);
    await settle(page, skill);

    const lab = labOf(page, "replay-first");
    const cheats = [
        ["Honest certificate", /Accepted/],
        ["Swap in an easier goal", /check 1/],
        ["Claim one step less fuel", /check 2/],
        ["Chain two facts that do not meet", /check 3/],
        ["Drop the last node", /check 4/],
        ["Just assume the goal", /check 4.*still assumes/s],
    ];

    for (const [label, wanted] of cheats) {
        await lab.locator(".tamper-buttons button", { hasText: label }).click();
        const said = await eventually(
            async () => ((await lab.locator(".tamper .lab-verdict").count()) > 0 ? lab.locator(".tamper .lab-verdict").innerText() : ""),
            (text) => wanted.test(text),
            `"${label}" should answer ${wanted}`,
        );

        console.log(`  ${wanted.test(said) ? "✓" : "✗"} ${label}: ${said.slice(0, 70)}`);
    }

    await shoot(page, "x-tamper");
    expect(noise.length === 0, `the page logged errors: ${noise.slice(0, 3).join(" | ")}`);
    await context.close();
};

const integers = async (browser) => {
    section("Integer targets");

    const { context, page, noise } = await fresh(browser);
    const skill = checks.find((entry) => entry.slug === "which-integers");

    await open(page, skill.slug, skill.title);
    await settle(page, skill);

    const lab = labOf(page, "targets-first");
    const marks = async () => (await lab.locator(".row .row-mark").allInnerTexts()).join("");

    expect((await marks()) === "✓✓✓", `on exact all three claims verify, got ${await marks()}`);

    await lab.locator(".segment", { hasText: "--target=js" }).click();
    await lab.locator(".row-bad").first().waitFor({ timeout: 30000 });
    expect((await marks()) === "✗✗✓", `on js the two claims about an unknown x are refused, got ${await marks()}`);

    await lab.locator(".segment", { hasText: "--target=eco-native" }).click();
    await page.waitForFunction(() => document.querySelectorAll("section.lab .row-good").length === 2, null, { timeout: 30000 });
    expect((await marks()) === "✗✓✓", `on eco-native only x < x + 1 is refused, got ${await marks()}`);
    console.log("  ✓ exact ✓✓✓, js ✗✗✓, eco-native ✗✓✓");

    await shoot(page, "x-targets");
    expect(noise.length === 0, `the page logged errors: ${noise.slice(0, 3).join(" | ")}`);
    await context.close();
};

// Some tasks are practice for one particular move. A proof that gets through
// without that move must not count, and neither must a proof of some other
// claim.
// The main skill is the one nothing else stands on.
const summitOf = (entries) => entries.find((entry) => !entries.some((other) => other.needs.includes(entry.slug)));

const sidesteps = async (browser) => {
    section("Tasks that cannot be sidestepped");

    const { context, page, noise } = await fresh(browser);
    const summitSlug = summitOf(checks).slug;

    const refused = async (slug, change, wanted, what) => {
        const skill = checks.find((entry) => entry.slug === slug);

        await open(page, skill.slug, skill.title);
        await settle(page, skill);

        const lab = labOf(page, skill.lab);
        const starting = await page.inputValue(`#editor-${skill.lab}`);

        // The result on screen goes stale with the first change to the code,
        // and is fresh again once the new code has been through the prover.
        await page.fill(`#editor-${skill.lab}`, change(skill.solution, starting));
        await lab.locator(".lab-report.lab-stale").waitFor({ timeout: 5000 });
        await lab.locator(".lab-actions .button-primary").click();
        await lab.locator(".lab-report:not(.lab-stale)").waitFor({ timeout: 60000 });

        const said = await eventually(
            async () => ((await lab.locator(".lab-verdict.lab-open").count()) > 0 ? lab.locator(".lab-verdict.lab-open").innerText() : ""),
            (text) => wanted.test(text),
            `${skill.title}: ${what} should be answered with ${wanted}`,
        );

        expect((await lab.locator(".row-bad").count()) === 0, `${skill.title}: ${what} should be a proof the prover accepts`);
        expect((await page.locator(".finish-done").count()) === 0, `${skill.title}: ${what} must not master the skill`);
        console.log(`  ✓ ${skill.title}: ${said.replace(/\s+/g, " ").slice(0, 78)}`);

        return lab;
    };

    await refused(
        "induction",
        (solution) => solution.replace("(rewrite (appendAssoc rest b c) refl)", "refl"),
        /practice for/,
        "a proof that leaves out the rewrite",
    );

    await refused(
        "reusing-a-proof",
        (solution) =>
            solution.replace(
                /notFour b =[\s\S]*$/,
                [
                    "notFour b =",
                    "    case b of",
                    "        True ->",
                    "            claim (equal (b |> not |> not |> not |> not) b) refl",
                    "",
                    "        False ->",
                    "            claim (equal (b |> not |> not |> not |> not) b) refl",
                    "",
                ].join("\n"),
            ),
        /practice for/,
        "a second case analysis in place of the lemma",
    );

    // The library's own shorthand for the step the task asks for is not
    // imported, and spelling it with its module name does not get round that.
    await refused(
        "letting-it-search",
        (_, starting) => starting.replace(/\bauto\b/, "(Proof.induct a)"),
        /by hand/,
        "a proof that lets induct pick the stack",
    );

    await refused(
        "prove-a-new-claim",
        (solution) => solution.replace("(rewrite (doubleSize rest) omega)", "refl"),
        /practice for/,
        "a bare refl in the Push branch",
    );

    // A claim that starts out false is put right by the learner. The goal to
    // reach would give the answer away, so it is not shown, and proving some
    // other claim instead does not count.
    const repair = await refused(
        "proof-by-running-it",
        (solution) => solution.replace("|> Stack.push 2 ", "").replace("            2\n", "            1\n"),
        /no longer the claim/,
        "a proof of a different claim",
    );

    expect((await repair.locator(".lab-target").count()) === 0, "the task that asks for a number to be fixed must not show the goal that holds the number");

    // Stating and proving are told apart where the goal to reach is shown.
    for (const [slug, wanted] of [
        ["writing-a-claim", /reads your claim back/],
        ["induction", /as Verified/],
    ]) {
        const skill = checks.find((entry) => entry.slug === slug);

        await open(page, skill.slug, skill.title);
        await settle(page, skill);

        const label = await labOf(page, skill.lab).locator(".lab-target-label").innerText();

        expect(wanted.test(label), `${skill.title}: the goal to reach should be introduced with ${wanted}, saw: ${label}`);
    }

    console.log("  ✓ the goal to reach says whether to state it or to prove it");

    // Where the task gives the claim in English, turning it into a claim is
    // the skill. The goal to reach stays folded away until it is asked for.
    for (const slug of ["state-any-claim", summitSlug]) {
        const skill = checks.find((entry) => entry.slug === slug);

        await open(page, skill.slug, skill.title);
        await settle(page, skill);

        const fold = labOf(page, skill.lab).locator("details.lab-target-fold");

        expect((await fold.count()) === 1, `${skill.title}: the goal to reach should be folded away`);
        expect(!(await fold.locator(".lab-target").isVisible()), `${skill.title}: the goal to reach is on show before it was asked for`);
        await fold.locator("summary").click();
        await eventually(() => fold.locator(".lab-target").isVisible(), (shown) => shown, `${skill.title}: asking for the goal to reach shows it`);
        expect((await fold.locator(".lab-target .prover").count()) > 0, `${skill.title}: the fold holds the goal to reach`);
    }

    console.log("  ✓ a claim given in English keeps its goal folded away until asked");

    // The main skill asks for a proof and for answers. Neither is enough alone.
    const summit = summitOf(checks);

    await open(page, summit.slug, summit.title);
    await settle(page, summit);
    await answer(page, summit);
    expect((await page.locator(".finish-done").count()) === 0, `${summit.title}: mastered by its answers alone, before its proof was done`);
    await solve(page, summit);
    await page.locator(".finish-done").waitFor({ timeout: 5000 });
    console.log(`  ✓ ${summit.title}: the answers alone do not count, the answers and the proof do`);

    expect(noise.length === 0, `the page logged errors: ${noise.slice(0, 3).join(" | ")}`);
    await context.close();
};

const mistakes = async (browser) => {
    section("Wrong answers, locks and shortcuts");

    const { context, page, noise } = await fresh(browser);
    const total = checks.length;

    // A wrong quiz answer explains itself and masters nothing.
    const quiz = checks.find((entry) => entry.slug === "which-integers");
    await open(page, quiz.slug, quiz.title);
    await settle(page, quiz);
    expect((await page.locator(".stands-on-warning").count()) === 1, "a skill whose prerequisites are open says so");

    const question = page.locator(".check .question").first();
    const wrong = [0, 1, 2, 3].find((option) => !quiz.answers[0].includes(option));
    await question.locator(".option").nth(wrong).click();
    await question.locator(".option-bad").waitFor({ timeout: 5000 });
    expect((await question.locator(".option-why").count()) === 1, "a wrong option shows why it is wrong");
    expect((await page.locator(".finish-done").count()) === 0, "a wrong answer masters nothing");
    expect((await progress(page)) === `0 / ${total}`, "a wrong answer leaves the progress alone");
    await question.locator(".option").nth(quiz.answers[0][0]).click();
    await question.locator(".lab-passed").waitFor({ timeout: 5000 });
    await page.locator(".finish-done").waitFor({ timeout: 5000 });
    console.log("  ✓ a wrong answer is explained and masters nothing, the right one after it does");

    // Broken code is reported as broken, and Reset brings the start back.
    const claim = checks.find((entry) => entry.slug === "writing-a-claim");
    await open(page, claim.slug, claim.title);
    await settle(page, claim);
    const lab = labOf(page, claim.lab);
    const before = await page.inputValue(`#editor-${claim.lab}`);
    await page.fill(`#editor-${claim.lab}`, "this is not elm");
    await lab.locator(".lab-actions .button-primary").click();
    await lab.locator(".row-bad", { hasText: "could not read the file" }).waitFor({ timeout: 30000 });
    await lab.locator(".lab-actions button", { hasText: "Reset" }).click();
    await eventually(() => page.inputValue(`#editor-${claim.lab}`), (text) => text === before, "Reset restores the starting code");
    console.log("  ✓ broken code is reported, Reset restores the start");

    // Keyboard: Tab indents, Ctrl+Enter runs.
    await page.focus(`#editor-${claim.lab}`);
    await page.evaluate(() => {
        const editor = document.activeElement;

        editor.setSelectionRange(editor.value.length, editor.value.length);
    });
    const lastLine = before.split("\n").pop();
    const indent = lastLine.slice(0, lastLine.length - lastLine.trimStart().length);
    // No pauses between the keys: an indentation that waited for the next
    // redraw would be overwritten by the letter typed after it.
    await page.keyboard.press("Enter");
    await page.keyboard.press("Tab");
    await page.keyboard.type("xy =");
    await page.keyboard.press("Enter");
    await page.keyboard.type("z");
    await eventually(
        () => page.inputValue(`#editor-${claim.lab}`),
        (text) => text === `${before}\n${indent}    xy =\n${indent}        z`,
        "Enter keeps the indentation, goes deeper after an equals sign, and Tab adds four spaces, even when typing fast",
    );
    expect((await page.evaluate(() => document.activeElement?.id)) === `editor-${claim.lab}`, "Tab keeps the focus in the editor");
    await page.keyboard.press("Escape");
    await eventually(() => page.evaluate(() => document.activeElement?.id), (id) => id === `run-${claim.lab}`, "Escape moves the focus on to the Run button");
    await page.focus(`#editor-${claim.lab}`);
    await page.keyboard.press("Control+Enter");
    await lab.locator(".lab-report:not(.lab-stale)").waitFor({ timeout: 30000 });
    console.log("  ✓ Tab indents, Ctrl+Enter runs the prover");

    // Hints come one at a time, and a shown solution passes.
    await lab.locator(".lab-actions button", { hasText: "Reset" }).click();
    await lab.locator(".lab-actions button", { hasText: "Hint" }).click();
    await eventually(() => lab.locator(".lab-hint").count(), (count) => count === 1, "one click gives one hint");
    expect(await lab.locator(".lab-actions button", { hasText: "Hint" }).isDisabled(), "the Hint button switches off when the hints run out");
    await lab.locator(".lab-actions button", { hasText: "Show a solution" }).click();
    await lab.locator(".lab-verdict.lab-passed").waitFor({ timeout: 30000 });
    console.log("  ✓ hints come one at a time, the shown solution passes");

    // Skipping is allowed and counts.
    const tests = checks.find((entry) => entry.slug === "tests-vs-proofs");
    await open(page, tests.slug, tests.title);
    const count = await progress(page);
    await page.locator("button.link", { hasText: "Mark it as mastered" }).click();
    await page.locator(".finish-done").waitFor({ timeout: 5000 });
    await eventually(() => progress(page), (text) => text !== count, "Mark it as mastered counts");
    console.log("  ✓ a skill can be marked as mastered by hand");

    // The course is drawn dark. It stays dark until the reader picks the
    // light theme, whatever the system is set to, and then the choice sticks.
    const theme = () => page.locator(".app").getAttribute("data-theme");

    expect((await theme()) === "dark", "a reader who never chose a theme should get the dark one");
    await page.locator(".theme-toggle").click();
    await eventually(theme, (name) => name === "light", "the theme button switches to light");
    await shoot(page, "x-light-lesson");
    await page.reload({ waitUntil: "load" });
    await page.locator(".progress-count").waitFor();
    expect((await theme()) === "light", "the chosen theme survives a reload");
    await page.evaluate(() => {
        window.location.hash = "";
    });
    await page.locator(".card").first().waitFor();
    await shoot(page, "x-light-home");
    await page.locator(".theme-toggle").click();
    await eventually(theme, (name) => name === "dark", "the theme button switches back to dark");
    console.log("  ✓ the course starts dark, and the light theme sticks once it is chosen");

    // An earlier page followed the system setting and kept that under
    // another name. A reader who comes back with one of those gets the dark
    // course, and keeps every skill they had mastered.
    const kept = await progress(page);

    await page.evaluate(() => {
        const key = "elm-prove-skill-tree-v1";
        const { mastered } = JSON.parse(window.localStorage.getItem(key));

        window.localStorage.setItem(key, JSON.stringify({ mastered, theme: "light" }));
    });
    await page.reload({ waitUntil: "load" });
    await page.locator(".progress-count").waitFor();
    expect((await theme()) === "dark", "progress saved by the earlier page should open in the dark theme");
    expect((await progress(page)) === kept, `progress saved by the earlier page should be kept: ${kept} became ${await progress(page)}`);
    console.log("  ✓ progress saved by the earlier page opens dark, with nothing lost");

    expect(noise.length === 0, `the page logged errors: ${noise.slice(0, 3).join(" | ")}`);
    await context.close();
};

// Every lesson explains its idea with a picture as well as in words. Each one
// is checked the way a reader meets it: it is there, it says what it shows,
// its labels fit, and one with several frames steps through all of them.
const pictures = async (browser) => {
    section("Pictures");

    // Movement is switched off, so a frame can be measured as soon as it is drawn.
    const context = await browser.newContext({ viewport: { width: 1440, height: 900 }, reducedMotion: "reduce" });
    const page = await context.newPage();
    const noise = [];

    page.on("pageerror", (error) => noise.push(`page error: ${error.message}`));
    await page.goto(url(""), { waitUntil: "load" });
    await page.locator(".progress-count").waitFor();

    const names = checks.flatMap((skill) => skill.figures.map((figure) => figure.id));
    const highlighted = new Set();
    let frames = 0;
    let marked = 0;

    expect(new Set(names).size === names.length, "two pictures share a name");

    for (const skill of checks) {
        await open(page, skill.slug, skill.title);
        // A lab that runs by itself prints its rows a moment after the lesson
        // opens, and they push the pictures under it down the page.
        await settle(page, skill);

        expect(skill.figures.length > 0, `${skill.title} has no picture`);
        expect((await page.locator(".lesson .fig").count()) === skill.figures.length, `${skill.title} should show ${skill.figures.length} picture(s)`);

        for (const figure of skill.figures) {
            const box = page.locator(`.lesson .fig[data-figure="${figure.id}"]`);
            const where = `${skill.title}, picture ${figure.id}`;

            expect((await box.count()) === 1, `${where}: on the page exactly once`);

            const said = await box.evaluate((node) => ({
                alt: (node.querySelector("svg.fig-canvas").getAttribute("aria-label") || "").trim(),
                caption: node.querySelector("figcaption").textContent.trim(),
                swipe: getComputedStyle(node.querySelector(".fig-swipe")).display,
            }));

            expect(said.alt.length > 0, `${where}: says what it shows to someone who cannot see it`);
            expect(said.caption.length > 0, `${where}: has a caption`);
            expect(said.swipe === "none", `${where}: asks to be swiped although it fits`);
            expect((await box.locator(".fig-steps").count()) === (figure.frames > 1 ? 1 : 0), `${where}: ${figure.frames > 1 ? "has frames but no way to step through them" : "has one frame and yet offers steps"}`);

            for (let frame = 0; frame < figure.frames; frame += 1) {
                if (figure.frames > 1) {
                    await eventually(() => box.locator(".fig-count").innerText(), (text) => text.trim() === `${frame + 1} of ${figure.frames}`, `${where}: should be on frame ${frame + 1} of ${figure.frames}`);
                    expect((await box.locator(".fig-note").innerText()).replace(/^\s*\d+ of \d+\s*/, "").trim().length > 0, `${where}, frame ${frame + 1}: says what happens in it`);
                }

                const wrong = await box.evaluate(blemishes);
                const strokes = await covered(page, box);

                expect(wrong.length === 0, `${where}, frame ${frame + 1}: ${wrong.join("; ")}`);
                expect(strokes.hidden.length === 0, `${where}, frame ${frame + 1}: ${strokes.hidden.join("; ")}`);
                frames += 1;
                marked += strokes.read;

                if (strokes.strokes > 0) {
                    highlighted.add(figure.id);
                }

                if (frame < figure.frames - 1) {
                    await box.locator(".fig-next").click();
                }
            }

            if (figure.frames > 1) {
                expect((await box.locator(".fig-next").count()) === 0, `${where}: offers a next step after the last frame`);
                await box.locator(".fig-buttons button", { hasText: "Back" }).click();
                await eventually(() => box.locator(".fig-count").innerText(), (text) => text.trim() === `${figure.frames - 1} of ${figure.frames}`, `${where}: Back goes one frame back`);
                await box.locator(".fig-next").click();
                await box.locator(".fig-buttons button", { hasText: "Start again" }).click();
                await eventually(() => box.locator(".fig-count").innerText(), (text) => text.trim() === `1 of ${figure.frames}`, `${where}: Start again goes back to the first frame`);
                expect(await box.locator(".fig-buttons button", { hasText: "Back" }).isDisabled(), `${where}: Back is switched off on the first frame`);
            }
        }
    }

    console.log(`  ✓ ${names.length} pictures in ${checks.length} lessons, ${frames} frames: all labelled, nothing off the canvas, nothing overlapping`);
    console.log(`  ✓ ${marked} highlighted labels can still be read through the highlighter`);

    // The page that lays every frame out side by side, for looking them over.
    await page.evaluate(() => {
        window.location.hash = "every-picture";
    });
    await page.locator(".gallery").waitFor();

    const laidOut = await page.evaluate((own) => [...document.querySelectorAll(".gallery .fig")].filter((figure) => own.includes(figure.dataset.figure)).reduce((sum, figure) => sum + figure.querySelectorAll(".fig-stage").length, 0), names);

    expect(laidOut === frames, `the page of every picture lays out ${laidOut} frames, and the lessons hold ${frames}`);
    expect((await page.evaluate(() => new Set([...document.querySelectorAll("[id]")].map((node) => node.id)).size === document.querySelectorAll("[id]").length)), "two elements on the page of every picture share an id");
    await shoot(page, "x-every-picture");
    console.log(`  ✓ the page of every picture lays out all ${frames} frames`);

    expect(noise.length === 0, `the page logged errors: ${noise.slice(0, 3).join(" | ")}`);
    await context.close();

    // With movement on, a shape that carries a key is not drawn afresh in the
    // next frame: it is the same shape, moved, so the reader sees it travel.
    const moving = await fresh(browser);
    const lesson = checks.find((entry) => entry.figures.some((figure) => figure.id === "push-then-pop"));

    await open(moving.page, lesson.slug, lesson.title);

    const stepped = moving.page.locator('.lesson .fig[data-figure="push-then-pop"]');

    expect((await stepped.locator(".fig-new").count()) === 0, "a picture nobody has stepped yet already marks shapes as new");

    const before = await stepped.evaluate((node) => {
        const glider = node.querySelector(".fig-glide");

        glider.dataset.kept = "yes";

        return glider.style.transform;
    });

    await stepped.locator(".fig-next").click();
    await eventually(
        () => stepped.evaluate((node) => node.querySelector('.fig-glide[data-kept="yes"]')?.style.transform || "gone"),
        (now) => now !== "gone" && now !== before,
        "a shape with a key should move to its new place, not be drawn afresh",
    );
    expect((await stepped.locator(".fig-new").count()) > 0, "what a step adds to a picture should be marked as new, so that it fades in");
    expect((await stepped.evaluate((node) => getComputedStyle(node.querySelector(".fig-glide")).transitionDuration)) !== "0s", "a keyed shape should travel, not jump");
    console.log("  ✓ a keyed shape travels to its new place");

    // Back to the first frame, so that the walk through every picture below starts where a reader starts.
    await stepped.locator(".fig-buttons button", { hasText: "Back" }).click();
    await eventually(() => stepped.locator(".fig-count").innerText(), (text) => text.trim().startsWith("1 of "), "Back returns the picture to its first frame");

    // A frame the reader stepped to is drawn differently from one that was
    // there from the start: what is new in it fades in. So every picture with
    // several frames is stepped through once more with movement on. A step
    // may fade in what it adds and nothing else: the rest of the picture
    // stays put. And the highlighter is looked at again, in the light theme,
    // where it is mixed into the drawing another way.
    await moving.page.locator(".theme-toggle").click();
    await eventually(() => moving.page.locator(".app").getAttribute("data-theme"), (theme) => theme === "light", "the theme button switches to light");

    let stepping = 0;
    let steps = 0;
    let added = 0;

    for (const skill of checks) {
        const several = skill.figures.filter((figure) => figure.frames > 1);

        if (several.length > 0) {
            await open(moving.page, skill.slug, skill.title);
            await settle(moving.page, skill);
        }

        for (const figure of several) {
            const box = moving.page.locator(`.lesson .fig[data-figure="${figure.id}"]`);
            const where = `${skill.title}, picture ${figure.id}`;

            expect((await box.locator(".fig-count").innerText()).trim() === `1 of ${figure.frames}`, `${where}: should be on its first frame before it is stepped`);

            for (let frame = 1; frame < figure.frames; frame += 1) {
                await box.evaluate((node) =>
                    node.querySelectorAll("svg.fig-canvas .fig-shape").forEach((shape) => {
                        shape.dataset.seen = "yes";
                    }),
                );
                await box.locator(".fig-next").click();
                await eventually(() => box.locator(".fig-count").innerText(), (text) => text.trim() === `${frame + 1} of ${figure.frames}`, `${where}: should step to frame ${frame + 1}`);

                const fades = await box.evaluate((node) => {
                    const shapes = [...node.querySelectorAll("svg.fig-canvas .fig-shape")];
                    const fading = (shape) => shape.getAnimations().some((animation) => animation.animationName === "fig-in");
                    const seen = (shape) => shape.dataset.seen === "yes";

                    return {
                        again: shapes.filter((shape) => seen(shape) && fading(shape)).length,
                        sudden: shapes.filter((shape) => !seen(shape) && !fading(shape)).length,
                        added: shapes.filter((shape) => !seen(shape)).length,
                    };
                });

                expect(fades.again === 0, `${where}, stepping to frame ${frame + 1}: ${fades.again} shape(s) that were already drawn fade in again`);
                expect(fades.sudden === 0, `${where}, stepping to frame ${frame + 1}: ${fades.sudden} new shape(s) appear without fading in`);
                steps += 1;
                added += fades.added;

                if (highlighted.has(figure.id)) {
                    // Jump to where every fade and glide ends up; they stay in force there, as they do for a reader.
                    await moving.page.evaluate(() => document.getAnimations().forEach((animation) => animation.finish()));

                    const strokes = await covered(moving.page, box);

                    expect(strokes.hidden.length === 0, `${where}, stepped to frame ${frame + 1} in the light theme: ${strokes.hidden.join("; ")}`);
                    stepping += strokes.read;
                }
            }
        }
    }

    console.log(`  ✓ ${steps} steps fade in the ${added} shapes they add, and nothing that was already drawn`);
    console.log(`  ✓ ${stepping} highlighted labels can still be read in frames that were stepped to, in the light theme`);

    expect(moving.noise.length === 0, `the page logged errors: ${moving.noise.slice(0, 3).join(" | ")}`);
    await moving.context.close();
};

const narrow = async (browser) => {
    section("Narrow screens");

    const pictured = ["proof-by-running-it", "replaying-a-proof", "know-what-you-trust", "which-integers", "what-a-proof-assumes"];

    for (const width of [390, 820]) {
        const { context, page, noise } = await fresh(browser, { width, height: 844 });
        const overflow = () => page.evaluate(() => document.documentElement.scrollWidth - window.innerWidth);

        expect((await overflow()) <= 1, `the home page scrolls sideways at ${width}px`);

        // The tree keeps its labels readable, so on a phone it is wider than
        // the screen and scrolls inside its own box. The page has to say so.
        const treeScrolls = await page.evaluate(() => {
            const box = document.querySelector(".map-scroll");

            return box.scrollWidth > box.clientWidth + 1;
        });

        expect((await page.locator(".map-hint").count()) === (treeScrolls ? 1 : 0), `at ${width}px the tree ${treeScrolls ? "scrolls sideways without saying so" : "fits, yet the page says it does not"}`);
        await shoot(page, `x-narrow-${width}-home`);

        for (const skill of checks) {
            await open(page, skill.slug, skill.title);
            await settle(page, skill);
            expect((await overflow()) <= 1, `${skill.title} scrolls sideways at ${width}px by ${await overflow()}px`);
            expect((await clipped(page)) === 0, `${skill.title}: a table is cut off at ${width}px`);

            // A picture keeps its labels readable, so in a narrow column it
            // scrolls inside its own box. It has to say so, and only then.
            const silent = await page.evaluate(() =>
                [...document.querySelectorAll(".lesson .fig")]
                    .filter((figure) => {
                        const stage = figure.querySelector(".fig-stage");
                        const scrolls = stage.scrollWidth > stage.clientWidth + 1;
                        const says = getComputedStyle(figure.querySelector(".fig-swipe")).display !== "none";

                        return scrolls !== says;
                    })
                    .map((figure) => figure.dataset.figure),
            );

            expect(silent.length === 0, `${skill.title}: at ${width}px the swipe hint and the picture disagree for ${silent.join(", ")}`);

            if (pictured.includes(skill.slug)) {
                await shoot(page, `x-narrow-${width}-${skill.slug}`);
            }
        }

        console.log(`  ✓ ${width}px: no page scrolls sideways, home and all ${checks.length} lessons, and a picture that scrolls says so`);
        expect(noise.length === 0, `the page logged errors: ${noise.slice(0, 3).join(" | ")}`);
        await context.close();
    }
};

// The audit keeps every line the course wrote within 84 columns. This checks
// the other half: at every window width a laptop is likely to have, an editor
// is wide enough to show 84 columns without scrolling.
const roomy = async (browser) => {
    section("Room for code");

    const skill = checks.find((entry) => entry.labs.length > 0);

    for (const width of [1000, 1090, 1190, 1300, 1440, 1920]) {
        const { context, page } = await fresh(browser, { width, height: 900 });

        await open(page, skill.slug, skill.title);

        const room = await page.evaluate(() => {
            const editor = document.querySelector(".editor");
            const style = getComputedStyle(editor.querySelector("textarea"));
            const ruler = document.createElement("span");

            ruler.style.font = style.font;
            ruler.style.whiteSpace = "pre";
            ruler.style.position = "absolute";
            ruler.style.visibility = "hidden";
            ruler.textContent = "x".repeat(84);
            document.body.appendChild(ruler);

            const needed = ruler.getBoundingClientRect().width + parseFloat(style.paddingLeft) + parseFloat(style.paddingRight);

            ruler.remove();

            return { have: editor.clientWidth, needed: Math.ceil(needed) };
        });

        expect(room.have >= room.needed, `in a ${width}px window an editor is ${room.have}px wide, and an 84 column line needs ${room.needed}px`);
        await context.close();
    }

    console.log("  ✓ an 84 column line fits the editor from 1000px to 1920px");
};

// ----------------------------------------------------------------------- main

(async () => {
    if (!fs.existsSync(pageFile)) {
        console.error(`${path.relative(root, pageFile)} does not exist. Run node scripts/js/build-course.js first.`);
        process.exit(2);
    }

    const { chromium } = loadPlaywright();
    const browser = await chromium.launch(args.chrome ? { executablePath: args.chrome } : {});
    const started = Date.now();

    try {
        await climb(browser);
        await tampering(browser);
        await integers(browser);
        await sidesteps(browser);
        await mistakes(browser);
        await pictures(browser);
        await narrow(browser);
        await roomy(browser);
    } catch (error) {
        failures.push(`the test itself stopped: ${error.message.split("\n")[0]}`);
        console.error(error);
    } finally {
        await browser.close();
    }

    const seconds = ((Date.now() - started) / 1000).toFixed(0);

    if (failures.length > 0) {
        console.error(`\n${failures.length} failure(s), ${passed} checks passed (${seconds} s)`);
        failures.forEach((failure) => console.error(`  ✗ ${failure}`));
        process.exit(1);
    }

    console.log(`\nall ${passed} checks passed (${seconds} s)`);
})();
