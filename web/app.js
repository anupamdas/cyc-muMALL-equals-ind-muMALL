"use strict";
const $ = id => document.getElementById(id);
const el = (tag, cls, text) => {
  const a = document.createElement(tag);
  if (cls) a.className = cls;
  if (text !== undefined) a.textContent = text;
  return a;
};
const M = (tag, ...parts) => {
  const n = document.createElementNS("http://www.w3.org/1998/Math/MathML", tag);
  n.append(...parts);
  return n;
};
const binaryOps = {tensor:"⊗", par:"⅋", with:"&", plus:"⊕"};
const units = {one:"1", zero:"0", top:"⊤", bot:"⊥"};
const ruleLabels = {ax:"ax", cut:"cut", ex:"ex", par:"⅋", tensor:"⊗", plusL:"⊕₁", plusR:"⊕₂", with:"&", one:"1", bot:"⊥", top:"⊤", mu:"μ", nu:"ν", coind:"ν coind"};
const vars = ["X","Y","Z","U","V","W"];
function binderName(i) { return i < vars.length ? vars[i] : "X" + (i - vars.length + 1); }
function formula(f, names, binders = [], group = false) {
  const tag = f[0];
  if (Object.hasOwn(units, tag)) return M(tag === "one" || tag === "zero" ? "mn" : "mo", units[tag]);
  if (tag === "var") return M("mi", binders[f[1]] ?? ("X" + f[1]));
  if (tag === "atom") {
    const id = names[f[1]] === undefined ? M("msub",M("mi","α"),M("mn",String(f[1]))) : M("mi", names[f[1]]);
    return f[2] ? id : M("msup", id, M("mo","⊥"));
  }
  let sub;
  if (tag === "nu" || tag === "mu") {
    const x = binderName(binders.length);
    sub = M("mrow", M("mo",tag === "nu" ? "ν" : "μ"),M("mi",x),M("mo","."),formula(f[1],names,[x,...binders]));
  } else {
    sub = M("mrow",formula(f[1],names,binders,true),M("mo",binaryOps[tag]),formula(f[2],names,binders,true));
  }
  return group ? M("mrow", M("mo","("),sub,M("mo",")")) : sub;
}
function sequent(s, names) {
  const row = M("mrow", M("mo","⊢"));
  s.forEach((f,i) => { if (i) row.append(M("mo",",")); row.append(formula(f,names)); });
  return M("math",row);
}
function ruleName(r, names) {
  const name = el("span","rule-name",ruleLabels[r[0]]);
  if (r[0] === "cut") {
    name.append("[" + r[1] + ", ",M("math",formula(r[2],names)),"]");
  } else if (r[0] === "coind") {
    name.append("(",M("math",formula(r[1],names)),")");
  } else if (r[0] === "ex" || r[0] === "tensor") {
    name.append("[" + r[1] + "]");
  }
  return name;
}
function inference(s, r, premises, names) {
  const inf = el("div","inference"), body = el("div","inf-body"), fraction = el("div","fraction");
  const above = el("div","premises"); above.append(...premises);
  const below = el("div","conclusion"); below.append(sequent(s,names));
  fraction.append(above,below); body.append(fraction,ruleName(r,names)); inf.append(body); return inf;
}
function renderCyclic(doc) {
  const views = doc.nodes.map((n,i) => {
    const row = el("div","equation"), label = el("div","eq-index");
    row.id = "eq-" + i;
    label.append(el("span","eqname",doc.labels[i]));
    if (i === doc.root) label.append(el("span","root","root"));
    const premises = n.refs.map(ref => {
      const a = el("a","proof-ref");
      a.href = "#eq-" + ref;
      a.title = "Go to equation " + doc.labels[ref];
      a.append(sequent(doc.nodes[ref].seq, doc.atoms),el("sup","refname",doc.labels[ref]));
      return a;
    });
    row.append(label,inference(n.seq,n.rule,premises,doc.atoms));
    return row;
  });
  $("cyclic-meta").textContent = doc.nodes.length + (doc.nodes.length === 1 ? " equation" : " equations");
  $("cyclic").replaceChildren(...views);
}
function countProof(tree) {
  const stack = [tree];
  let n = 0;
  while (stack.length) { const next = stack.pop(); n++; for (const child of next.children) stack.push(child); }
  return n;
}
function renderTree(t, names, depth) {
  if (depth === 0 && t.children.length) {
    const expand = el("button","expand","Expand premise");
    expand.type = "button";
    expand.addEventListener("click", () => { container.replaceWith(renderTree(t, names, 3)); });
    const container = el("div","inference");
    container.append(expand,sequent(t.seq,names));
    return container;
  }
  return inference(t.seq, t.rule, t.children.map(c => renderTree(c,names,depth - 1)),names);
}

let worker = null, cached = null, editTimer = null;
const source = $("source");
function stop() {
  if (worker) {
    worker.onmessage = null; worker.onerror = null; worker.terminate();
  }
  worker = null;
  $("cancel").hidden = true;
  $("convert").disabled = false;
}
function status(text = "", problem = false) {
  $("status").textContent = text;
  $("status").classList.toggle("problem",problem);
}
function clearOutput(text) {
  $("inductive").replaceChildren();
  $("output-meta").textContent = "";
  status(text);
}
function read() {
  clearTimeout(editTimer);
  try {
    cached = MuSyntax.parseDocument(source.value);
    renderCyclic(cached);
    return cached;
  } catch (e) {
    cached = null;
    $("cyclic-meta").textContent = "";
    $("cyclic").replaceChildren(el("p","problem",e.message));
    return null;
  }
}
function lineNumbers() {
  const n = source.value.split("\n").length;
  $("gutter").textContent = Array.from({length:n},(_,i) => i+1).join("\n");
  $("gutter").scrollTop = source.scrollTop;
}
function run() {
  stop();
  clearOutput("");
  const doc = read();
  if (!doc) { status("Correct the equation syntax shown above.",true); source.focus(); return; }
  status("Checking equations and translating the proof…");
  $("cancel").hidden = false;
  $("convert").disabled = true;
  const onError = () => {
    stop();
    status(location.protocol === "file:" ? "Open this page through a local HTTP server so the browser can start the proof engine." : "The browser could not run the proof engine. Reload the page or check the browser console.",true);
  };
  try {
    worker = new Worker("worker.js");
    worker.onerror = onError;
    worker.onmessage = event => {
      const result = event.data;
      if (result.status === "working") {
        status(result.message || "Searching for an inductive derivation…");
        if (result.message?.startsWith("Enumerating")) $("output-meta").textContent = "Unbounded search";
        return;
      }
      stop();
      $("output-meta").textContent = "";
      if (result.status === "ok") {
        try {
          const total = countProof(result.tree);
          const fold = total > 36;
          $("inductive").replaceChildren(renderTree(result.tree,doc.atoms,fold ? 3 : total));
          $("output-meta").textContent = total + (total === 1 ? " inference" : " inferences");
          status(fold ? "Select a folded premise to inspect its derivation." : "");
        } catch (e) { status("The engine returned a proof that the viewer could not display.",true); }
      } else {
        status(result.message || "The proof engine returned no derivation.",true);
      }
    };
    worker.postMessage({nodes:doc.nodes,root:doc.root});
  } catch (e) { onError(); }
}
function loadExample(index) {
  stop();
  source.value = MuSyntax.examples[index].source;
  $("examples").value = String(index);
  lineNumbers(); run();
}
const menu = $("examples");
menu.append(new Option("Choose example…", ""));
menu.options[0].disabled = true;
MuSyntax.examples.forEach((e,i) => menu.append(new Option(e.name,String(i))));
menu.addEventListener("change", () => { if (menu.value !== "") loadExample(Number(menu.value)); });
source.addEventListener("input", () => {
  stop(); cached = null; menu.value = "";
  clearOutput("Translate the edited equations to obtain their inductive derivation.");
  lineNumbers();
  $("cyclic-meta").textContent = ""; $("cyclic").replaceChildren();
  clearTimeout(editTimer); editTimer = setTimeout(read,140);
});
source.addEventListener("scroll",() => { $("gutter").scrollTop = source.scrollTop; });
$("convert").addEventListener("click",run);
$("cancel").addEventListener("click",() => { stop(); $("output-meta").textContent = ""; status("Translation stopped."); });
document.addEventListener("keydown",e => {
  if ((e.ctrlKey || e.metaKey) && e.key === "Enter" && !$("guide").open) { e.preventDefault(); run(); }
});
if (/Mac|iPhone|iPad/.test(navigator.platform)) $("shortcut").textContent = "⌘ ↵";
$("guide-open").addEventListener("click",() => $("guide").showModal());
$("guide-close").addEventListener("click",() => $("guide").close());
$("guide").addEventListener("click",e => { if (e.target === $("guide")) {
  const b = e.target.getBoundingClientRect();
  if (e.clientX < b.left || e.clientX > b.right || e.clientY < b.top || e.clientY > b.bottom) e.target.close();
}});
loadExample(0);
