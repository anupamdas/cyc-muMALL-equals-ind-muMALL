// Exercise the equation parser, the browser worker, and the compiled Rocq code.
// Run after building web/engine.js: node rocq/tests/regression.test.cjs
'use strict';
const assert = require('node:assert/strict');
const fs = require('node:fs');
const path = require('node:path');
const vm = require('node:vm');
const { Worker } = require('node:worker_threads');
const web = path.resolve(__dirname, '../../web');
const { parseDocument } = require(path.join(web, 'syntax.js'));
const source = name => fs.readFileSync(path.join(web, name), 'utf8');

const V = '(nu X. X)', M = '(mu X. X)';
const W = '(mu T. (T & T))';

// The exchanges below act on *occurrences*, including when both
// formulas look identical. The left route unfolds the first V and replaces
// the second via cut + axiom. The right route does the reverse. Repeating
// either route progresses. Alternating the routes prevents both V threads
// from surviving forever; the control thread only unfolds a least fixed point.
function switchingSystem(mode) {
  const route = (p, swap) => {
    const r = suffix => p + suffix;
    return [
      ...(swap ? [`${p} : |- ${W}, ${V}, ${V} = ex[1](${r('start')})`] : []),
      `${swap ? r('start') : p} : |- ${W}, ${V}, ${V} = ex[0](${r('nu')})`,
      `${r('nu')} : |- ${V}, ${W}, ${V} = nu(${r('cut')})`,
      `${r('cut')} : |- ${V}, ${W}, ${V} = cut[2, ${V}](${r('a')}, axiom)`,
      `${r('a')} : |- ${V}, ${V}, ${W} = ex[1](${r('b')})`,
      `${r('b')} : |- ${V}, ${W}, ${V} = ex[0](${swap ? 's' : r('c')})`,
      ...(!swap ? [`${r('c')} : |- ${W}, ${V}, ${V} = ex[1](s)`] : [])
    ];
  };
  const l = mode === 'right' ? 'r' : 'l', r = mode === 'left' ? 'l' : 'r';
  return [`s : |- ${W}, ${V}, ${V} = mu(fork)`,
    `fork : |- ${W} & ${W}, ${V}, ${V} = with(${l}, ${r})`,
    ...(mode === 'right' ? [] : route('l', false)),
    ...(mode === 'left' ? [] : route('r', true)),
    `axiom : |- ${M}, ${V} = ax`].join('\n');
}

// The 12 equations of TwoClocks.graph from Omniscience.v. Each return
// path restores both occurrences. It unfolds one of them, as chosen by &.
const twoClocks = [
  `s : |- ${W}, ${V}, ${V} = mu(fork)`,
  `fork : |- ${W} & ${W}, ${V}, ${V} = with(a,f)`,
  `a : |- ${W}, ${V}, ${V} = ex[0](b)`,
  `b : |- ${V}, ${W}, ${V} = nu(c)`,
  `c : |- ${V}, ${W}, ${V} = ex[0](d)`,
  `d : |- ${W}, ${V}, ${V} = ex[1](e)`,
  `e : |- ${W}, ${V}, ${V} = ex[1](s)`,
  `f : |- ${W}, ${V}, ${V} = ex[1](g)`,
  `g : |- ${W}, ${V}, ${V} = ex[0](h)`,
  `h : |- ${V}, ${W}, ${V} = nu(i)`,
  `i : |- ${V}, ${W}, ${V} = ex[0](j)`,
  `j : |- ${W}, ${V}, ${V} = ex[1](s)`
].join('\n');

// Nu unfolding over two nested, mixed-polarity fixed points, followed by axiom.
// The finite target must justify unfolding by an instance of coinduction.
const point = '(nu X. ((mu Y. (Y + X)) & (nu Y. X)))';
const dualPoint = '(mu X. ((nu Y. (Y & X)) + (mu Y. X)))';
const opened = `((mu Y. (Y + ${point})) & (nu Y. ${point}))`;
const dualOpened = `((nu Y. (Y & ${dualPoint})) + (mu Y. ${dualPoint}))`;
const nestedFold = `s : |- ${point}, ${dualOpened} = nu(t)\nt : |- ${opened}, ${dualOpened} = ax`;

const cases = [
  ['identity', 's : |- a, ~a = ax', 'ready', true],
  ['cut inside a cycle', `s : |- ${V} = nu(c)\nc : |- ${V} = cut[0,1](u,b)\nu : |- 1 = one\nb : |- bot, ${V} = bot(s)`, 'ready', true],
  ['trace born at a cut', `s : |- top = cut[0,${V}](p,d)\np : |- ${V} = nu(p)\nd : |- ${M}, top = ex[0](t)\nt : |- top, ${M} = top`, 'ready', true],
  ['outer recurring nu', 's : |- nu X. mu Y. X = nu(t)\nt : |- mu Y. (nu X. mu Y. X) = mu(s)', 'ready', true],
  ['outer recurring mu', 's : |- mu X. nu Y. X = mu(t)\nt : |- nu Y. (mu X. nu Y. X) = nu(s)', 'rejected'],
  ['finite mu prefix', `s : |- mu X. nu Y. Y = mu(p)\np : |- ${V} = nu(p)`, 'ready', true],
  ['trace returns after two periods', `s : |- ${V}, ${V} = nu(p)\np : |- ${V}, ${V} = ex[0](s)`, 'ready'],
  ['unreachable mu loop', `s : |- 1 = one\np : |- ${M} = mu(p)`, 'ready', true],
  ['inactive nu alongside mu', `s : |- ${M}, ${V} = mu(s)`, 'rejected'],
  ['tensor duplicates context', 's : |- a * a, ~a = tensor[1](p,p)\np : |- a, ~a = ax', 'rejected'],
  ['with shares context', 's : |- a & a, ~a = with(p,p)\np : |- a, ~a = ax', 'ready', true],
  ['bad split', 's : |- a * a, ~a = tensor[2](p,p)\np : |- a, ~a = ax', 'rejected'],
  ['exchange beyond context', 's : |- 1 = ex[0](s)', 'rejected'],
  ['finite unfolding beneath mixed binders', nestedFold, 'ready', true],
  ['two persistent clocks', twoClocks, 'ready', true],
  ['only the left route', switchingSystem('left'), 'ready'],
  ['only the right route', switchingSystem('right'), 'ready'],
  ['bad alternating return path', switchingSystem('both'), 'rejected']
];

// Run the same worker script as a visitor. Real worker threads let a stuck
// computation fail a test without preventing its deadline from firing.
function runWorker(doc) {
  return new Promise((resolve, reject) => {
    const setup = `
      const {parentPort, workerData} = require('node:worker_threads');
      const fs = require('node:fs'), path = require('node:path'), vm = require('node:vm');
      const context = vm.createContext({ console, TextEncoder, TextDecoder, setTimeout, clearTimeout });
      context.self = context;
      context.postMessage = msg => parentPort.postMessage(msg);
      context.importScripts = f => vm.runInContext(fs.readFileSync(path.join(workerData, f), 'utf8'), context, {filename:f});
      context.importScripts('worker.js');
      parentPort.on('message', data => context.onmessage({data}));`;
    const worker = new Worker(setup, {eval:true, workerData:web});
    const timeout = setTimeout(() => { worker.terminate(); reject(Error('worker deadline exceeded')); }, 30000);
    const stop = () => { clearTimeout(timeout); worker.terminate(); };
    worker.on('error', err => { stop(); reject(err); });
    worker.on('message', msg => {
      if (msg.status === 'working') return;
      stop(); resolve(msg);
    });
    worker.postMessage(doc);
  });
}

async function main() {
  globalThis.self = globalThis; globalThis.require = require;
  vm.runInThisContext(source('engine.js'), {filename:'engine.js'});
  const prepare = doc => JSON.parse(globalThis.muPrepare(JSON.stringify(doc)));
  assert.throws(() => parseDocument('s : |- nu X. Y = nu(s)'), /unbound/i);
  const open = {nodes:[{seq:[['top'],['var',0]],rule:['top'],refs:[]}],root:0};
  assert.equal(prepare(open).status, 'error', 'an unbound variable must be refused at the transport boundary');
  const one = parseDocument('s : |- 1 = one');
  assert.equal(prepare({...one, root:1}).status, 'error', 'root index must be in bounds');
  assert.equal(prepare(one).status, 'ready');
  const exhaustive = JSON.parse(globalThis.muExhaustive());
  assert.equal(exhaustive.status, 'ok', 'the exhaustive search must find the one rule');
  assert.deepEqual(exhaustive.tree, {rule:['one'], seq:[['one']], children:[]});
  for (const [name, input, state, translate] of cases) {
    const doc = parseDocument(input);
    const result = prepare(doc);
    assert.equal(result.status, state, name + ': ' + JSON.stringify(result));
    if (translate) {
      const output = await runWorker(doc);
      assert.equal(output.status, 'ok', name + ': ' + JSON.stringify(output));
      assert.deepEqual(output.tree.seq, doc.nodes[doc.root].seq, name + ' conclusion');
    }
    console.log('ok', name);
  }
}
main().catch(err => { console.error(err); process.exitCode = 1; });
