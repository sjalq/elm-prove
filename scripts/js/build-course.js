#!/usr/bin/env node
// Builds the skill tree course into one self-contained HTML file.
//
//   node scripts/js/build-course.js [--dev] [--no-verify] [--words] [--out=docs/formal-verification-skill-tree.html]
//
// Before it writes anything it audits the course: every example is run
// through the real prover, every snippet through elm-format, and every lesson
// through the vocabulary and style checks. Any finding fails the build.
//
// --dev        skip optimisation and minification, for faster rebuilds
// --no-verify  skip the audit
// --words      also list how much of its word budget each lesson uses

const fs = require("fs");
const path = require("path");
const { execFileSync, spawnSync } = require("child_process");

const root = path.resolve(__dirname, "..", "..");
const course = path.join(root, "course");
const args = process.argv.slice(2);
const dev = args.includes("--dev");
const verify = !args.includes("--no-verify");
const listWords = args.includes("--words");
const outArg = args.find((arg) => arg.startsWith("--out="));
const out = path.resolve(root, outArg ? outArg.slice("--out=".length) : "docs/formal-verification-skill-tree.html");

const run = (command, commandArgs, cwd) =>
    execFileSync(command, commandArgs, { cwd, stdio: ["ignore", "pipe", "pipe"], maxBuffer: 256 * 1024 * 1024 }).toString();

const elmMake = (entry, output, flags) => {
    try {
        run("elm", ["make", entry, ...flags, `--output=${output}`], course);
    } catch (error) {
        console.error(String(error.stderr || error.message));
        process.exit(1);
    }
};

const walk = (directory) =>
    fs.readdirSync(directory, { withFileTypes: true }).flatMap((entry) => {
        const full = path.join(directory, entry.name);
        return entry.isDirectory() ? walk(full) : [full];
    });

// ---------------------------------------------------------------- the audit

const elmFormat = (source) => {
    const result = spawnSync("elm-format", ["--stdin"], { input: source, encoding: "utf8" });
    return result.status === 0 ? { ok: true, formatted: result.stdout } : { ok: false, error: (result.stderr || result.stdout).trim() };
};

const wrapped = (snippet) => {
    const header = "module Snippet exposing (..)\n\n\n";

    switch (snippet.shape) {
        case "module":
            return snippet.code.trimEnd() + "\n";
        case "declarations":
            return header + snippet.code.trimEnd() + "\n";
        default:
            return (
                header +
                "value =\n" +
                snippet.code
                    .split("\n")
                    .map((line) => (line.length > 0 ? "    " + line : line))
                    .join("\n") +
                "\n"
            );
    }
};

// A call wrapped around one bracketed argument, such as `f (g x)` inside
// brackets, reads better as a pipe: `(x |> g |> f)`.
const nestedCall = /\(\s*(?:[A-Z]\w*\.)*[a-z]\w*\s+\([^()]*\)\s*\)/;

const firstDifference = (a, b) => {
    const left = a.split("\n");
    const right = b.split("\n");
    const index = left.findIndex((line, at) => line !== right[at]);
    return index < 0 ? `line ${Math.min(left.length, right.length) + 1}` : `line ${index + 1}:\n      have: ${left[index]}\n      want: ${right[index]}`;
};

const snippetFindings = (snippets) =>
    snippets.flatMap((snippet) => {
        const source = wrapped(snippet);
        const result = elmFormat(source);
        const style = nestedCall.test(snippet.code)
            ? [{ place: snippet.place, problem: `nested brackets where a pipe would do: ${snippet.code.match(nestedCall)[0]}` }]
            : [];

        if (!result.ok) {
            return [{ place: snippet.place, problem: `elm-format cannot parse it: ${result.error.split("\n").slice(0, 6).join(" ")}` }, ...style];
        }

        return result.formatted === source
            ? style
            : [{ place: snippet.place, problem: `is not formatted the way elm-format would, first at ${firstDifference(source, result.formatted)}` }, ...style];
    });

// A lesson that shows what a command prints has to show what it prints. Only
// the prover's own CLI is ever run, from the repo root.
const transcriptFindings = (transcripts) =>
    transcripts.flatMap((transcript) => {
        const [program, ...commandArgs] = transcript.command.split(" ");

        if (program !== "elm-prove") {
            return [{ place: transcript.place, problem: `only elm-prove transcripts can be checked, not: ${transcript.command}` }];
        }

        const result = spawnSync("node", [path.join(root, "bin", "elm-prove.js"), ...commandArgs], { cwd: root, encoding: "utf8" });
        // Spaces at the end of a line cannot be seen, so they do not count.
        const lines = (text) => text.split("\n").map((line) => line.trimEnd());
        const printed = lines((result.stdout || "").trim());
        const shown = lines(transcript.printed);

        // A line of dots stands for lines left out. Every other line has to
        // be a real line of the output, in the order it was printed.
        const elided = shown.some((line) => line.trim() === "...");
        const inOrder = shown
            .filter((line) => line.trim() !== "...")
            .reduce((from, line) => (from < 0 ? from : printed.indexOf(line, from) + 1 || -1), 0);
        const faithful = elided ? inOrder >= 0 : printed.join("\n") === shown.join("\n");

        return faithful
            ? []
            : [{ place: transcript.place, problem: `\`${transcript.command}\` really prints:\n${printed.slice(0, 12).join("\n")}` }];
    });

const forbidden = [
    { needle: "<" + "|", what: "the backward pipe" },
    { needle: String.fromCharCode(8212), what: "an em dash" },
    { needle: String.fromCharCode(8211), what: "an en dash" },
];

const ownFileFindings = () => {
    // The typeface is not text: read as text, its bytes spell anything.
    const files = [...walk(path.join(course, "src")), ...walk(path.join(course, "static")), __filename].filter((file) => !file.endsWith(".woff2"));

    const text = files.flatMap((file) => {
        const content = fs.readFileSync(file, "utf8");
        return forbidden
            .filter((rule) => content.includes(rule.needle))
            .map((rule) => ({ place: path.relative(root, file), problem: `contains ${rule.what}` }));
    });

    const validation = spawnSync("elm-format", ["--validate", path.join(course, "src")], { encoding: "utf8" });
    const unformatted =
        validation.status === 0
            ? []
            : JSON.parse(validation.stdout || "[]").map((entry) => ({ place: path.relative(root, entry.path), problem: "is not elm-format clean" }));

    return [...text, ...unformatted];
};

const audit = () =>
    new Promise((resolve) => {
        const compiled = path.join(course, "build", "verify.js");
        console.log("elm make (audit)");
        elmMake("src/Verify.elm", compiled, []);

        // What the lessons quote from or restate: the examples, the prover's
        // own sources and proofs, the architecture test, and the one line
        // in which the project describes itself.
        const repo = ["examples", "src", "proofs", "tests"]
            .flatMap((directory) => walk(path.join(root, directory)))
            .filter((file) => file.endsWith(".elm") && !file.includes("elm-stuff"))
            .concat([path.join(root, "package.json")])
            .map((file) => ({ path: path.relative(root, file), content: fs.readFileSync(file, "utf8") }));

        // Elm warns about dev mode on every start; that is not a finding.
        const warn = console.warn;
        console.warn = () => {};
        delete require.cache[compiled];
        const { Elm } = require(compiled);
        const started = Date.now();
        const app = Elm.Verify.init({ flags: { repo } });
        console.warn = warn;

        app.ports.report.subscribe((result) => {
            const findings = [
                ...result.findings,
                ...snippetFindings(result.snippets),
                ...transcriptFindings(result.transcripts),
                ...ownFileFindings(),
            ];
            // How each skill is mastered, for scripts/js/test-course.js.
            fs.writeFileSync(path.join(course, "build", "checks.json"), JSON.stringify(result.checks, null, 2));

            if (listWords) {
                console.log(`words of explanation per lesson, of a budget of ${result.budget}:`);
                [...result.checks]
                    .sort((a, b) => b.words - a.words)
                    .forEach((lesson) => console.log(`  ${String(lesson.words).padStart(4)}  ${lesson.title}`));
            }

            resolve({ findings, snippets: result.snippets.length, seconds: (Date.now() - started) / 1000 });
        });
    });

// ----------------------------------------------------------------- the page

const inlineSafe = (source) => source.replace(/<\/script/gi, "<\\/script").replace(/<!--/g, "<\\!--");

const read = (name) => fs.readFileSync(path.join(course, "static", name), "utf8");

const page = () => {
    const compiled = path.join(course, "build", dev ? "course.dev.js" : "course.js");
    console.log(`elm make (${dev ? "dev" : "optimised"})`);
    elmMake("src/Main.elm", compiled, dev ? [] : ["--optimize"]);

    const elm = dev ? fs.readFileSync(compiled, "utf8") : run("esbuild", [compiled, "--minify", "--target=es2019", "--log-level=warning"], course);

    // The typefaces travel inside the page, so the course reads the same
    // offline and on a machine that never heard of them. Each is a subset cut
    // by scripts/js/subset-course-fonts.js.
    const faces = [
        { name: "Figtree", files: ["figtree", "figtree-italic"], licence: "figtree-OFL.txt" },
        { name: "JetBrains Mono", files: ["jetbrains-mono"], licence: "jetbrains-mono-OFL.txt" },
    ];

    // Their licence asks that every copy carry the copyright notice and the
    // licence, so both go into the page, above the rules that hold the fonts.
    const notices = faces.map((face) => {
        const licence = read(path.join("fonts", face.licence)).trim();

        if (licence.includes("*/")) {
            throw new Error(`the licence of ${face.name} would end the comment it is placed in`);
        }

        return `/* This page carries a subset of the ${face.name} typeface, in the @font-face rules below.\n\n${licence}\n*/`;
    });

    const embedded = faces
        .flatMap((face) => face.files)
        .reduce((css, file) => {
            const slot = `/*FONT:${file}*/`;

            if (css.split(slot).length !== 2) {
                throw new Error(`style.css should name ${slot} exactly once`);
            }

            return css.replace(slot, () => `data:font/woff2;base64,${fs.readFileSync(path.join(course, "static", "fonts", `${file}.woff2`)).toString("base64")}`);
        }, read("style.css").trim());

    if (embedded.includes("/*FONT")) {
        throw new Error("style.css names a font this script does not embed");
    }

    const style = `${notices.join("\n\n")}\n\n${embedded}`;

    const html = read("page.html")
        .replace("/*STYLE*/", () => style)
        .replace("/*ELM*/", () => inlineSafe(elm.trim()))
        .replace("/*SHIM*/", () => inlineSafe(read("shim.js").trim()));

    fs.mkdirSync(path.dirname(out), { recursive: true });
    fs.writeFileSync(out, html);
    console.log(`wrote ${path.relative(root, out)} (${(html.length / 1024).toFixed(0)} KB)`);
};

(async () => {
    if (verify) {
        const result = await audit();

        if (result.findings.length > 0) {
            result.findings.forEach((finding) => console.error(`\n  ✗ ${finding.place}\n    ${finding.problem}`));
            console.error(`\n${result.findings.length} finding(s). Nothing was written.`);
            process.exit(1);
        }

        console.log(`audit clean: every example ran through the prover, ${result.snippets} snippets through elm-format (${result.seconds.toFixed(1)} s)`);
    }

    page();
})();
