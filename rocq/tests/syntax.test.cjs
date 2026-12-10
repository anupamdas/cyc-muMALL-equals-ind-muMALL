"use strict";
const test = require("node:test");
const assert = require("node:assert/strict");
const {parseDocument, examples, InputError} = require("../../web/syntax.js");

test("shared backreference, ordered premises and head principal", () => {
  const d = parseDocument(examples[0].source);
  assert.deepEqual(d.nodes.map(x => x.refs),[[1],[2,0],[]]);
  assert.deepEqual(d.nodes[0].seq,[["nu",["with",["one"],["var",0]]]]);
  assert.equal(d.root,0);
});
test("unicode, overrides, comments, shadowing and display names", () => {
  const d = parseDocument("first : ⊢ μX. νY. (X ⊕ Y) = mu(first) # comment\nother : ⊢ a, ~a = ax\nroot other");
  assert.equal(d.root,1);
  assert.deepEqual(d.nodes[0].seq,[["mu",["nu",["plus",["var",1],["var",0]]]]]);
  assert.deepEqual(d.atoms,["a"]);
  assert.deepEqual(d.nodes[1].seq,[["atom",0,true],["atom",0,false]]);
  assert.deepEqual(parseDocument("s : |- nu X. mu X. X = nu(s)").nodes[0].seq,[["nu",["mu",["var",0]]]]);
});
test("operator precedence, ordered cut data and empty conclusion", () => {
  const d=parseDocument("p : |- = cut[0, a + b * c](p,p)");
  assert.deepEqual(d.nodes[0],{seq:[],rule:["cut",0,["plus",["atom",0,true],["tensor",["atom",1,true],["atom",2,true]]]],refs:[0,0]});
  assert.deepEqual(parseDocument("s : |- 1 & 0 + top = top").nodes[0].seq,
    [["plus",["with",["one"],["zero"]],["top"]]]);
});
test("all examples parse",() => examples.forEach(e => assert.ok(parseDocument(e.source))));
test("source locations for undefined names, malformed input and free variables",() => {
  for (const [source,word] of [
    ["z : |- 1 = nu(p)","unknown equation"],["p : |- X = ax","unbound variable"],
    ["s : |- 1 = one\ns : |- 1 = one","declared twice"],["s : |- mu x. x = mu(s)","uppercase"],
    ["s : |- ~X = ax","lowercase atom"],["s : |- ~nu = ax","lowercase atom"],
    ["s : |- 1 = ex[-1](s)","unexpected character"],["s : |- 1 = ex[99999999999999999999](s)","supported range"],
    ["s : |- 1 = with(s)","expected"],["s : |- 1 = ax extra","unexpected text"],["","#"],
    ["s : |- 0 = constructor","unknown cyclic rule"],["s : |- 1 = one\nroot q","unknown equation"]]) {
    assert.throws(() => parseDocument(source),e => e instanceof InputError && e.line > 0 && e.column > 0 && (word==="#" || e.message.includes(word)),source);
  }
});

test("the visitor's two-clock example matches the verification guide", () => {
  const guide = require("node:fs").readFileSync(require("node:path").join(__dirname, "../PROGRESS.md"), "utf8");
  const example = examples.find(e => e.name === "Two clocks");
  assert.equal(example.source, guide.match(/```text\n([\s\S]*?)\n```/)[1]);
  const doc = parseDocument(example.source);
  assert.equal(doc.nodes.length,12);
  assert.deepEqual(doc.nodes[1].refs,[2,7]);
  assert.deepEqual(doc.nodes[6].refs,[0]);
  assert.deepEqual(doc.nodes[11].refs,[0]);
});
