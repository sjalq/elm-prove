#!/usr/bin/env node
// node scripts/js/build-workshop.js [--out=docs/formal-verification-workshop.html] [--dev]
// The resulting file has no network or local-server dependency.
const fs = require("node:fs");
const path = require("node:path");
const {execFileSync, spawnSync} = require("node:child_process");

const root = path.resolve(__dirname, "../..");
const dir = path.join(root, "workshop");
const output = path.resolve(root, process.argv.find(a => a.startsWith("--out="))?.slice(6)
    || "docs/formal-verification-workshop.html");
const dev = process.argv.includes("--dev");
const compress = !dev && spawnSync("esbuild", ["--version"]).status === 0;
const read = name => fs.readFileSync(path.join(dir, "public", name), "utf8");
fs.mkdirSync(path.join(dir, "build"), {recursive: true});

function compile(cwd, entry, outputName) {
    const target = path.join(dir, "build", outputName + ".js");
    execFileSync("elm", ["make", entry, ...(dev ? [] : ["--optimize"]), "--output=" + target],
        {cwd, stdio: "inherit"});
    return compress ? execFileSync("esbuild", [target, "--minify", "--target=es2019", "--charset=utf8"],
        {maxBuffer: 64 * 1024 * 1024, encoding: "utf8"}) : fs.readFileSync(target, "utf8");
}

function audit(data) {
    const declarations = "module Snippet exposing (..)\n\n\n";
    const snippets = new Set(data.labs.map(s => s + "\n"));
    for (const example of data.undo) snippets.add(declarations + example + "\n");
    for (const lesson of data.lessons) {
        if (lesson.source && !fs.existsSync(path.join(root, lesson.source))) {
            data.problems.push("Missing project link " + lesson.source);
        }
        if (!lesson.code) continue;
        const value = lesson.shape === "expression"
            ? "example =\n" + lesson.code.split("\n").map(s => s && "    " + s).join("\n")
            : lesson.code;
        snippets.add(declarations + value + "\n");
    }
    if (!dev) {
        execFileSync("elm-format", ["src", "--validate"], {cwd: dir, stdio: "inherit"});
        for (const source of snippets) {
            const check = spawnSync("elm-format", ["--stdin"], {input: source, encoding: "utf8"});
            if (check.error) throw check.error;
            if (check.status !== 0 || check.stdout !== source || source.includes("<|")) {
                data.problems.push("Check Elm formatting or pipe direction\n" + source + "\n" + check.stderr);
            }
        }
    }
    if (data.problems.length) throw new Error(data.problems.join("\n"));
    fs.writeFileSync(path.join(dir, "build", "checks.json"), JSON.stringify(data.lessons, null, 2));
    console.log("Checked " + data.lessons.length + " lessons, " + data.terms + " terms and " + snippets.size + " Elm examples.");
}

function packagePage() {
    const ui = compile(dir, "src/Workshop.elm", "app");
    const checker = compile(root, "src/Prover/Main.elm", "checker") + "\n" + read("worker.js");
    const parts = {APP: ui, PROVER: checker, BRIDGE: read("browser.js"), STYLE: read("workshop.css")};
    const html = read("page.html").replace(/\/\*(APP|PROVER|BRIDGE|STYLE)\*\//g,
        (_, key) => parts[key].replace(/<\/script/gi, "<\\/script"));
    fs.mkdirSync(path.dirname(output), {recursive: true});
    const temp = path.join(path.dirname(output), "." + path.basename(output) + "." + process.pid);
    fs.writeFileSync(temp, html);
    fs.renameSync(temp, output);
    console.log("Built " + path.relative(root, output) + " (" + Math.ceil(Buffer.byteLength(html) / 1024) + " KiB)");
}

compile(dir, "src/WorkshopChecks.elm", "checks");
const checks = require(path.join(dir, "build", "checks.js")).Elm.WorkshopChecks.init({flags: null});
checks.ports.results.subscribe(data => {
    audit(data);
    packagePage();
});

