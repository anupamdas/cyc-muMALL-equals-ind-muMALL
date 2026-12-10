/* Browser workers and the command-line reader share the same extracted
   entry points. Only the worker lifecycle and display live outside Rocq. */
(function (host) {
  "use strict";
  function runProof(engine, graph, report) {
    report({status: "working", message: "Checking rule instances and progress on reachable loops…"});
    const ready = JSON.parse(engine.muPrepare(JSON.stringify(graph)));
    if (ready.status !== "ready") return ready;
    for (const depth of [3, 5, 8]) {
      const result = JSON.parse(engine.muQuick(depth));
      if (result.status !== "working") return result;
      report(result);
    }
    report({status: "working", message: "Searching finite derivations by increasing depth. You can stop this search at any time."});
    return JSON.parse(engine.muExhaustive());
  }
  if (typeof module === "object" && module.exports) module.exports = runProof;
  else host.runProof = runProof;
})(globalThis);
