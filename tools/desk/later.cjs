// The clock nine days ahead, so that the site shows the stories of days to come. desk.mjs loads it into a second server and into
// their pages.
const Now = Date, ahead = 9 * 864e5;
globalThis.Date = new Proxy(Now, {
  construct: (_, a) => (a.length ? new Now(...a) : new Now(Now.now() + ahead)),
  get: (t, k) => (k === "now" ? () => Now.now() + ahead : Reflect.get(t, k)),
});
