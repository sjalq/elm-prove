#!/usr/bin/env node
// After build-workshop.js, run this with Playwright installed or pass
// --playwright=/path/to/playwright-core [--chrome=...] [--page=...].
const assert = require("node:assert/strict");
const path = require("node:path");
const {pathToFileURL} = require("node:url");
const root = path.resolve(__dirname, "../..");
const arg = name => process.argv.find(v => v.startsWith("--" + name + "="))?.slice(name.length + 3);
const {chromium} = require(arg("playwright") || "playwright-core");
const lessons = require(path.join(root, "workshop/build/checks.json"));
const url = pathToFileURL(path.resolve(root, arg("page") || "docs/formal-verification-workshop.html")).href;
const key = "elm-prove.workshop.v1";
const slug = n => lessons[n - 1].slug;
const normalize = text => text.trim().replace(/\s+/g, " ");
const byReviewPrompt = new Map(lessons.map(l => [normalize(l.reviewPrompt), l]));
assert.equal(byReviewPrompt.size, lessons.length, "Review questions must be distinguishable by prompt");

async function test(browser) {
    const ctx = await browser.newContext({offline: true, colorScheme: "light", viewport: {width: 1300, height: 940}});
    const page = await ctx.newPage();
    const errors = [];
    const clearGraph = async () => {
        const overlap = await page.evaluate(() => {
            const cards = [...document.querySelectorAll(".graph .knot")].map(node => ({
                n: node.dataset.node, r: node.getBoundingClientRect()
            }));
            return cards.filter(({n, r}) => cards.some(({n: other, r:b}) =>
                n !== other && r.top < b.bottom && r.bottom > b.top && r.left < b.right && r.right > b.left
            )).map(({n})=>n);
        });
        assert.deepEqual(overlap, [], "Overlapping skill cards " + overlap);
    };
    page.on("pageerror", e => errors.push(e.message));
    page.on("request", req => {
        if (/^https?:/.test(req.url())) errors.push("Unexpected web request " + req.url());
    });
    page.setDefaultTimeout(8000);
    const loc = selector => page.locator(selector);
    const frames = () => page.evaluate(() => new Promise(resolve => requestAnimationFrame(() => requestAnimationFrame(() => resolve()))));
    const saved = () => page.evaluate(k => JSON.parse(localStorage.getItem(k)), key);
    const visit = async (n, suffix = "") => {
        const hash = (typeof n === "number" ? slug(n) : n) + suffix;
        await page.goto(url + "#" + hash);
        await page.waitForSelector("h1");
        await frames();
        if (typeof n === "number") {
            assert.equal(await loc("#outline [aria-current]").getAttribute("href"), "#" + slug(n), "Route " + hash);
        }
    };
    const click = async selector => {
        await loc(selector).click();
        await frames();
    };
    const tab = part => '.lessonTabs [data-part="' + part + '"]';
    const onTab = async part => {
        assert.equal(await loc(".lessonTabs [aria-current=page]").getAttribute("data-part"), part);
    };
    const tests = async lesson => {
        await click(tab("check"));
        await onTab("check");
        assert.ok(page.url().endsWith("#" + lesson.slug + "/check"));
        assert.equal(await loc(".workedProof").count(), 0);
        assert.equal(await loc("#check section.challenge:visible").count(), 2);
        assert.equal(await loc("#check button.answer:visible").count(), 4);
        assert.equal(await loc("#exercise:visible").count(), lesson.challenge ? 1 : 0);
        if (lesson.n !== 1) assert.equal(await loc("#check button.answer:enabled").count(), 4);
    };
    const answer = async (mode, label, expected = true) => {
        const choices = loc('[data-q="' + mode + '"] button.answer');
        await choices.first().waitFor();
        const content = (await choices.allTextContents()).map(normalize);
        const index = content.indexOf(normalize(label));
        assert.ok(index >= 0, "Missing answer " + label + " in " + content);
        await choices.nth(expected ? index : 1-index).click();
        await loc("#feedback-" + mode + ".feedback" + (expected ? ":not(.bad)" : ".bad")).waitFor();
        assert.equal(await loc("#feedback-" + mode).evaluate(el => el.classList.contains("bad")), !expected);
        assert.equal(await choices.nth(expected ? index : 1-index).getAttribute("aria-pressed"),"true");
    };
    const verdict = async (button, name, pass) => {
        await button.click();
        await frames();
        const host = loc("#report-" + name);
        const result = host.locator(".result");
        await result.waitFor();
        const message = await result.innerText();
        assert.ok(!message.includes("interrupted"), message);
        assert.equal(await result.evaluate(el => !el.classList.contains("fail")), pass, name + " " + message);
        return message;
    };
    const frameCheck = async n => {
        const issue = await page.evaluate(async () => {
            const paint = () => new Promise(resolve => requestAnimationFrame(() => requestAnimationFrame(() => resolve())));
            const q = selector => document.querySelector(selector);
            const all = selector => [...document.querySelectorAll(selector)];
            const overflow = () => document.documentElement.scrollWidth > innerWidth + 1;
            if (overflow()) return "page overflow";
            if (!q("#words[open] dt") || !q("#words dd")?.getClientRects().length) return "missing or hidden terms";
            if (!q(".lessonTabs [data-part=''][aria-current=page]") || q("#work")) return "wrong tab";
            if (all("#words dt").length !== new Set(all("#words dt").map(el => el.textContent)).size) return "repeated term";
            const presets = all(".workedProof .choices .toggle");
            for (const choice of presets.length ? presets : [null]) {
                if (choice) {choice.click(); await paint();}
                if (overflow()) return "variant overflow";
                const rows = all("#evaluation .calc");
                if (rows.length < 2) return "incomplete calculation";
                for (const row of rows) {
                    row.click();
                    await paint();
                    if (!row.querySelector("mark") || row.getAttribute("aria-pressed") !== "true") return "no focus on " + row.textContent;
                    if (!q(".evalReason")?.textContent.trim() || all('.calc[aria-pressed="true"]').length !== 1) return "no explanation";
                    if (overflow()) return "step overflow";
                }
                q("button.nextStep").click();
                await paint();
                if (rows[0].getAttribute("aria-pressed") !== "true") return "restart did not select first row";
            }
            return "";
        });
        assert.equal(issue, "", "Lesson " + n + " " + issue);
    };

    await visit("tree");
    assert.equal(await loc(".goalChoice").count(), 6);
    assert.equal(await loc(".knot").count(), lessons.length + 1);
    await clearGraph();
    const edges = await loc(".branches path").evaluateAll(list => list.map(node => node.dataset.edge));
    for (const l of lessons) for (const dep of l.needs) assert.ok(edges.includes(l.n + "-" + dep));
    await click(".undoGo");
    assert.deepEqual(await loc(".docValue").allTextContents(), ["Draft","Draft"]);
    assert.deepEqual(await loc(".docHistory").allTextContents(), ["Idea","Empty"]);
    await click(".undoGo");
    assert.deepEqual(await loc(".docValue").allTextContents(), ["Idea","Draft"]);
    await click(".demoCheck");
    await loc(".proofResults").waitFor();
    assert.equal(await loc(".proofOutput").count(), 5);
    await click(".undoReset");
    await click(".goalChoice.recommended");
    assert.equal(await loc(".knot").count(), 16);
    await clearGraph();
    await click(".orient:not(.active)");
    assert.equal(await loc(".knot").first().getAttribute("data-node"), "1");
    await click(".branchIntro .primary");
    assert.equal((await saved()).branch, slug(16));
    await onTab("");
    assert.ok(await loc("#words dl").isVisible());
    await click("#words summary");
    assert.equal(await loc("#words dl").isVisible(),false);
    await click("#words summary");
    assert.equal(await loc(".checkCount").innerText(), "0/2");
    assert.equal(await loc(tab("lab")).count(), 0);
    assert.match(await loc("#words dl").innerText(), /String/);
    assert.ok((await loc("#words dt").allTextContents()).includes("→"));
    assert.match(await loc(".seeSource pre").textContent(), /previous :: _/);
    assert.match(await loc(".testResult").innerText(), /Fail/);
    await page.getByText("One click", {exact:true}).click();
    await loc(".testResult.goodText").waitFor();
    assert.equal(await loc("#words").evaluate(d => d.open), true);
    await click("#evaluation .nextStep");
    assert.match(await loc(".evalReason").innerText(), /lost Idea/);
    await tests(lessons[0]);
    assert.equal(await loc("#check button.answer:enabled").count(), 4);
    await click(tab(""));
    assert.match(await loc(".evalReason").innerText(), /lost Idea/);
    assert.ok(await loc("#words dl").isVisible());
    await click("#evaluation .evalControls button:first-of-type");
    assert.match(await loc(".evalReason").innerText(), /Final/);
    await visit(16,"/words");
    assert.deepEqual((await loc("#words dt").allTextContents()).slice(0,2), ["reduction","refl"]);
    assert.match(await loc(".evalGoal").innerText(), /Just/);
    await click('#words a[href="#' + slug(15) + '"]');
    assert.ok(page.url().endsWith("#"+slug(15)));
    await page.goBack();
    await frames();
    assert.ok(page.url().endsWith("#"+slug(16)+"/words"));
    assert.equal(await loc("#words").evaluate(e=>e.open),true);
    await click(".workedProof .choices button:last-child");
    await click(".calculation .calc:last-child");
    assert.match(await loc(".evalReason").innerText(), /disproves/);
    await visit(8);
    await click(".formula .toggle:nth-child(3)");
    assert.match(await loc(".flash").innerText(), /colon/);
    await click(".formula .toggle:first-child");
    assert.match(await loc(".flash").innerText(), /for every/);
    await visit(30);
    const selects = loc(".statusChoices select");
    for (const [i,status] of ["Queued","Running","Finished","Cancelled"].entries()) {
        await selects.nth(0).selectOption(String(i));
        for (let j = 0; j < 4; ++j) {
            await selects.nth(1).selectOption(String(j));
            await frames();
            const computed = await loc(".calc code").nth(2).textContent();
            const expected = i >= 2 ? status : [
                ["Running","Queued","Cancelled","Cancelled"],
                ["Running","Finished","Cancelled","Cancelled"]
            ][i][j];
            assert.equal(computed,expected);
        }
    }

    await visit(16, "/repair");
    await verdict(loc("#repair form button"), "repair", false);
    await loc("#repair-value").fill("Just ( x, rest )");
    await verdict(loc("#repair form button"), "repair", true);
    await visit(17,"/compare");
    await verdict(loc("#compare button.primary"), "attempts", true);
    await visit(16,"/exercise");
    await onTab("check");
    assert.equal(await loc(".checkCount").innerText(), "0/3");
    await loc("#task-value").fill("todo");
    await verdict(loc("#exercise form button"), "solve12", false);
    assert.ok(!(await saved()).lessons[slug(16)]?.solved);
    await click(tab("lab"));
    await onTab("lab");
    await click(tab("check"));
    assert.equal(await loc("#task-value").inputValue(), "todo");
    assert.ok(await loc("#report-solve12 .fail").isVisible());
    await visit(1);
    await click(".sectionNext .primary");
    await onTab("check");
    await answer("solo", lessons[0].solo, false);
    await click(tab(""));
    await click(tab("check"));
    assert.ok(await loc("#feedback-solo.bad").isVisible());
    await answer("solo", lessons[0].solo);
    assert.equal(await loc(".checkCount").innerText(), "1/2");
    assert.match(await loc("#progress").innerText(), /0 of 69/);
    assert.equal(await loc('[data-q="guide"] button.answer:enabled').count(), 2);
    await answer("guide", lessons[0].guide, false);
    await answer("guide", lessons[0].guide);
    assert.equal((await saved()).lessons[slug(1)].aided, true);
    await page.reload();
    await loc("#progress").waitFor();
    await onTab("check");
    assert.equal(await loc(".checkCount").innerText(), "2/2");
    assert.equal(await loc("#work .selected:visible").count(), 2);
    assert.equal(await loc("#work .feedback:visible").count(), 2);
    await visit("22/check");
    await onTab("check");
    assert.equal(await loc("#check section.challenge:visible").count(), 2);
    assert.match(await loc("#progress").innerText(), /1 of 69/);
    console.log("Undo, navigation, definitions, repair and saved answers passed.");

    const tried = new Set();
    for (const l of lessons) {
        await visit(l.n);
        await frameCheck(l.n);
        assert.equal(await loc(tab("lab")).count(), l.labs.length ? 1 : 0);
        await tests(l);
        if (l.n > 1) {
            await answer("guide", l.guide);
            await answer("solo", l.solo);
        }
        if (l.challenge) {
            await loc("#task-value").fill(l.challenge);
            await verdict(loc("#exercise form button"), "solve" + l.labs[0], true);
        }
        const record = (await saved()).lessons[l.slug];
        assert.ok(record.guided && record.checked && (!l.challenge || record.solved), "Skill " + l.n);
        assert.equal(await loc(".checkCount").innerText(), l.challenge ? "3/3" : "2/2");
        await click("#work .another button");
        assert.equal(normalize(await loc("#q-mixed").textContent()), normalize(l.reviewPrompt));
        await answer("mixed", l.review);
        await click("#mixbody .primary");
        assert.match(await loc("#dBody").innerText(), /1 out of 1/);
        await page.keyboard.press("Escape");
        await loc("#dialog").waitFor({state:"hidden"});
        if (l.labs.length) {
            await click(tab("lab"));
            await onTab("lab");
            assert.ok(await loc("#lab textarea").isVisible());
        }
        for (const id of l.labs) {
            if (tried.has(id)) continue;
            tried.add(id);
            const lab = loc('details[data-lab="' + id + '"]');
            if (!await lab.evaluate(node => node.open)) await lab.locator("summary").first().click();
            const choices = lab.locator("[data-preset]");
            const count = Math.max(1, await choices.count());
            const check = lab.getByText("Check proof", {exact:true});
            const replay = lab.getByText("Replay original",{exact:true});
            for (let i = 0; i < count; ++i) {
                if (i > 0) await choices.nth(i).click();
                const pass = i === 0 ? id !== 5 : i === 1 ? [5,19,42].includes(id) : id === 32;
                await verdict(check, "lab"+id, pass);
                if (id === 42) await verdict(replay, "lab"+id, i !== 1);
            }
            if (id === 9) {
                await lab.locator("textarea").fill("same x =\n    claim (equal x x) todo");
                assert.ok(await lab.locator("details.words dl").isVisible());
                assert.match(await lab.locator("details.words dl").innerText(), /todo/);
                await verdict(check, "lab9", false);
                await choices.first().click();
                await verdict(check, "lab9", true);
            }
        }
        if (l.n % 10 === 0 || l.n === lessons.length) console.log("Completed " + l.n + " skills.");
    }
    assert.equal(tried.size,20);
    assert.match(await loc("#progress").innerText(), /69 of 69/);
    await click("#theme");
    await page.reload();
    await loc("#progress").waitFor();
    assert.equal(await page.evaluate(()=>document.documentElement.dataset.color), "night");
    await click(".find");
    await loc("#find").fill("refl");
    await click(".lookup:first-child");
    assert.ok(page.url().endsWith("#"+slug(15)));
    await click(".sidefoot .plain");
    for (let i = 0; i < 5; ++i) {
        const prompt = normalize(await loc("#q-mixed").textContent());
        const l = byReviewPrompt.get(prompt);
        assert.ok(l, "Unrecognised review question " + prompt);
        await answer("mixed",l.review);
        await click("#mixbody .primary");
    }
    assert.match(await loc("#dBody").innerText(),/5 out of 5/);
    await page.keyboard.press("Escape");
    await loc("#dialog").waitFor({state:"hidden"});
    await click(".sidefoot .mini");
    const downloadEvent = page.waitForEvent("download");
    await page.getByText("Download progress",{exact:true}).click();
    const file = await (await downloadEvent).path();
    await page.getByText("Reset progress",{exact:true}).click();
    await page.getByText("Clear saved progress",{exact:true}).click();
    await loc(".goalChoices").waitFor();
    assert.equal(Object.keys((await saved()).lessons).length,0);
    await click('#treeTools [aria-label="Course and saved progress"]');
    const load = async input => {
        const chooser = page.waitForEvent("filechooser");
        await page.getByText("Import progress",{exact:true}).click();
        await (await chooser).setFiles(input);
        await frames();
    };
    await load({name:"progress.json",mimeType:"application/json",buffer:require("fs").readFileSync(file)});
    await loc("#dBody .notice").waitFor();
    assert.equal(Object.keys((await saved()).lessons).length,lessons.length);
    await load({name:"invalid.json",mimeType:"application/json",buffer:Buffer.from('{"version":2}')});
    await loc("#dBody").getByText(/unchanged/).waitFor();
    assert.equal(Object.keys((await saved()).lessons).length,lessons.length);
    await page.keyboard.press("Escape");
    console.log("All exercises, lab presets, replay, practice and progress files passed.");
    for (const width of [1200,901,390,320]) {
        await page.setViewportSize({width,height:820});
        await visit("tree");
        assert.equal(await loc(".knot").count(),lessons.length+1);
        await clearGraph();
        for (const n of [0,1,8,16,26,35,42,45,54,61,69]) {
            if (n) await visit(n, "/words");
            const extra = await page.evaluate(()=>document.documentElement.scrollWidth-innerWidth);
            assert.equal(extra, 0, "Overflow at width " + width + " in lesson " + n);
            if (n) {
                await click(tab("check"));
                assert.equal(await loc("#check section.challenge:visible").count(), 2);
                assert.equal(await page.evaluate(()=>document.documentElement.scrollWidth-innerWidth),0, "Quiz overflow " + width + " in " + n);
            }
        }
        await visit(16);
        if (width < 1200) {
            await click(".lessonMain .exampleLinks a:first-child");
            assert.ok(await loc("#words[open] dd").first().isVisible());
            assert.ok(await loc("#words").evaluate(el => {
                const top = el.getBoundingClientRect().top;
                return top >= document.querySelector(".lessonTabs").getBoundingClientRect().bottom && top < innerHeight;
            }));
        }
        await click(tab("check"));
        await click(".reminder .exampleLinks a:first-child");
        await onTab("");
        assert.ok(await loc("#words[open] dl").isVisible());
        await page.goBack();
        await frames();
        await onTab("check");
        assert.ok(await loc("#work .feedback:visible").count() >= 2);
        await click(".reminder .exampleLinks a:last-child");
        await onTab("");
        assert.ok(await loc("#evaluation").evaluate(el => {
            const top = el.getBoundingClientRect().top;
            return top >= document.querySelector(".lessonTabs").getBoundingClientRect().bottom && top < innerHeight;
        }));
        await click(tab("check"));
        assert.equal(await loc("#work .answer.selected:visible").count(), 2);
        await click(tab("lab"));
        assert.ok(await loc("#lab textarea").isVisible());
        assert.equal(await page.evaluate(()=>document.documentElement.scrollWidth-innerWidth),0, "Lab overflow " + width);
        if (width < 901) {
            await click(".opener");
            await loc("#sidebar").waitFor();
            await click(".closer");
            await loc("#sidebar").waitFor({state:"hidden"});
        }
    }
    await page.evaluate(([k,slug])=>localStorage.setItem(k,JSON.stringify({version:1,lessons:{[slug]:{guided:true,checked:true}},last:slug,branch:"",color:"day",review:{}})), [key,slug(1)]);
    await page.reload();
    await loc("#progress").waitFor({state:"attached"});
    assert.match(await loc("#progress").textContent(),/1 of 69/);
    assert.deepEqual(errors, []);
    console.log("Mobile navigation, previous saves and offline operation passed.");
    await ctx.close();
}

(async () => {
    const browser = await chromium.launch({headless:true,executablePath:arg("chrome")});
    try {
        await test(browser);
    } finally {
        await browser.close();
    }
})().catch(error => {
    console.error(error);
    process.exitCode = 1;
});

