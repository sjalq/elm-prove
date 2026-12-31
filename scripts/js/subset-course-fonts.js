#!/usr/bin/env node
// Cuts the typefaces of the skill tree course down to the characters the
// course uses, and writes them where the build picks them up.
//
//   node scripts/js/subset-course-fonts.js --from=<folder with the font files>
//
// The folder has to hold the variable fonts as Google Fonts publishes them
// (github.com/google/fonts, under ofl/figtree and ofl/jetbrainsmono), named
// Figtree.ttf, Figtree-Italic.ttf and JetBrainsMono.ttf, with the licence of
// each as Figtree-OFL.txt and JetBrainsMono-OFL.txt. It needs fonttools
// (pyftsubset and fonttools on the path).
//
// The result is checked in, so the course builds without this step.

const fs = require("fs");
const path = require("path");
const { execFileSync } = require("child_process");

const root = path.resolve(__dirname, "..", "..");
const target = path.join(root, "course", "static", "fonts");
const fromArg = process.argv.slice(2).find((arg) => arg.startsWith("--from="));

if (!fromArg) {
    console.error("say where the font files are: --from=<folder>");
    process.exit(1);
}

const from = path.resolve(fromArg.slice("--from=".length));
const run = (command, args) => execFileSync(command, args, { stdio: ["ignore", "pipe", "inherit"] }).toString();

// Letters, figures and punctuation of English, and the few signs the lessons
// print: quotes, the ellipsis, arrows, and the for-all sign of a goal.
const text = "U+0020-007E,U+00A0-00FF,U+2018-201D,U+2022,U+2026,U+2190-2193,U+21D2,U+2200,U+2227,U+2228,U+2260,U+2264,U+2265,U+25CB,U+25CF";

const faces = [
    { source: "Figtree.ttf", out: "figtree.woff2", features: "kern,ccmp,locl,tnum,pnum,case,frac" },
    { source: "Figtree-Italic.ttf", out: "figtree-italic.woff2", features: "kern,ccmp,locl,tnum,pnum,case,frac" },
    // No calt: code is shown letter for letter, never as ligatures. Only the
    // weights the course uses are kept.
    { source: "JetBrainsMono.ttf", out: "jetbrains-mono.woff2", features: "kern,ccmp,locl,zero", weights: "wght=400:700" },
];

fs.mkdirSync(target, { recursive: true });

faces.forEach((face) => {
    const source = path.join(from, face.source);
    const narrowed = path.join(from, `narrowed-${face.source}`);

    if (face.weights) {
        run("fonttools", ["varLib.instancer", source, face.weights, `--output=${narrowed}`]);
    }

    run("pyftsubset", [
        face.weights ? narrowed : source,
        `--unicodes=${text}`,
        `--layout-features=${face.features}`,
        "--flavor=woff2",
        "--no-hinting",
        "--desubroutinize",
        `--output-file=${path.join(target, face.out)}`,
    ]);

    console.log(`${face.out}: ${(fs.statSync(path.join(target, face.out)).size / 1024).toFixed(1)} KB`);
});

[
    ["Figtree-OFL.txt", "figtree-OFL.txt"],
    ["JetBrainsMono-OFL.txt", "jetbrains-mono-OFL.txt"],
].forEach(([source, out]) => fs.copyFileSync(path.join(from, source), path.join(target, out)));

console.log(`written to ${path.relative(root, target)}`);
