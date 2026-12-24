/* Web Worker wrapper: one search per message, { state, side, opts } in, { action, info } out. */
importScripts('engine.js', 'ai.js');
self.onmessage = (e) => {
  const m = e.data;
  try {
    const info = {};
    const action = MatAI.chooseAction(m.state, m.side, Object.assign({}, m.opts, { info }));
    self.postMessage({ action, info });
  } catch (err) {
    self.postMessage({ error: String((err && err.message) || err) });
  }
};
