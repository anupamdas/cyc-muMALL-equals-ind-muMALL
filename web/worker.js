"use strict";
self.onmessage = ({data}) => {
  try {
    importScripts("engine.js");
    importScripts("runner.js");
    self.postMessage(runProof(self, data, message => self.postMessage(message)));
  } catch (e) {
    self.postMessage({status: "error", message: e.message || String(e)});
  }
};
