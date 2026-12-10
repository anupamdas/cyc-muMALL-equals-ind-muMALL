#!/usr/bin/env node
"use strict";
const fs = require("node:fs");
const {parseDocument} = require("../web/syntax.js");
const engine = require("../web/engine.js");
const runProof = require("../web/runner.js");

try {
  const [file, ...extra] = process.argv.slice(2);
  if (extra.length) throw new Error("Usage: node rocq/translate.cjs [equations-file]");
  const text = fs.readFileSync(file || 0, "utf8");
  const {nodes, root, labels, atoms} = parseDocument(text);
  const answer = runProof(engine, {nodes, root}, message => {
    if (process.stderr.isTTY) process.stderr.write(message.message + "\n");
  });
  if (answer.status === "ok") {
    process.stdout.write(JSON.stringify({root: labels[root], atoms, tree: answer.tree}, null, 2) + "\n");
  } else {
    process.stderr.write(answer.message + "\n");
    process.exitCode = answer.status === "rejected" ? 2 : 1;
  }
} catch (err) {
  process.stderr.write(err.message + "\n");
  process.exitCode = 1;
}
