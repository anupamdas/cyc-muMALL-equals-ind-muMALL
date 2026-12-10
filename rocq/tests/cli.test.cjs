const test = require("node:test");
const assert = require("node:assert/strict");
const path = require("node:path");
const {spawnSync} = require("node:child_process");
const cli = path.join(__dirname, "../translate.cjs");

test("CLI outputs a finite coinduction on stdin and rejects a least loop", () => {
  const run = input => spawnSync(process.execPath, [cli], {input, encoding: "utf8", timeout: 10000});
  const good = run("s : |- nu X. X = nu(s)\n");
  assert.equal(good.status, 0, good.stderr);
  const {root, atoms, tree} = JSON.parse(good.stdout);
  assert.equal(root, "s");
  assert.deepEqual(atoms, []);
  assert.deepEqual(tree.seq, [["nu", ["var", 0]]]);
  assert.equal(tree.rule[0], "coind");
  assert.equal(tree.children.length, 2);
  const bad = run("s : |- mu X. X = mu(s)\n");
  assert.equal(bad.status, 2);
  assert.match(bad.stderr, /loop/);
  assert.equal(bad.stdout, "");
});
