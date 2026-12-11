/* Browser workers and the command-line reader share the same extracted
   entry points. Only the worker lifecycle and display live outside Rocq. */
(function (host) {
  "use strict";
  function runProof(engine, graph, report) {
    report({status: "working", message: "Checking rule instances and progress on reachable loops…"});
    const ready = JSON.parse(engine.muPrepare(JSON.stringify(graph)));
    if (ready.status !== "ready") return ready;
    report({status: "working", message: "Constructing an inductive proof from the equations…"});
    return JSON.parse(engine.muConvert());
  }
  if (typeof module === "object" && module.exports) module.exports = runProof;
  else host.runProof = runProof;
})(globalThis);
