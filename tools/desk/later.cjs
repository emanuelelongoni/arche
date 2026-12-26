// The clock nine days ahead, so that the built site shows the stories of days to come:
//   NODE_OPTIONS="--require <this file>" npx next start -p 3101
const Now = Date, ahead = 9 * 864e5;
globalThis.Date = new Proxy(Now, {
  construct: (_, a) => (a.length ? new Now(...a) : new Now(Now.now() + ahead)),
  get: (t, k) => (k === "now" ? () => Now.now() + ahead : Reflect.get(t, k)),
});
