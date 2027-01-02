// What may leave a reader's browser about an error or a page: OBSERVABILITY.md, "On the site".
import { strict as assert } from "node:assert";
import { test } from "node:test";
import "../../scripts/hooks.mjs";

const { failed } = await import("../../lib/diagnostics/failed.ts");
const { bare, clean } = await import("../../lib/diagnostics/bare.ts");
const { archeServer } = await import("../../lib/mcp/server.ts");

const HERE = "https://www.arche.academy";
const thrown = (name: string, message: string, ...stack: string[]) => ({ name, message, stack: [`${name}: ${message}`, ...stack].join("\n") });
const OURS = `    at f (${HERE}/_next/static/chunks/0a~b_c.js:1:234)`;

test("an error is told by its kind and its place, and never by its message", () => {
  assert.deepEqual(failed(thrown("TypeError", "CANARY is not a function", OURS), HERE), { what: "TypeError", where: "chunks/0a~b_c.js:1:234" });
  // Firefox and Safari write a stack without the message, and the place otherwise.
  assert.deepEqual(failed({ name: "SyntaxError", message: "CANARY", stack: `f@${HERE}/_next/static/chunks/a.js:3:4\ng@${HERE}/read/x:1:1` }, HERE), { what: "SyntaxError", where: "chunks/a.js:3:4" });
  assert.deepEqual(failed(thrown("Error", "Minified React error #418; visit https://react.dev/errors/418?args[]=CANARY", OURS), HERE), { what: "React 418", where: "chunks/0a~b_c.js:1:234" });
  assert.deepEqual(failed(thrown("CANARY", "", OURS), HERE), { what: "other", where: "chunks/0a~b_c.js:1:234" });
  assert.deepEqual(failed(thrown("Error", "", `    at ${HERE}/board/CANARY?q=CANARY:12:3`), HERE), { what: "Error", where: "in the page" });
});

test("the place comes from the browser and never from the message", () => {
  const url = `bad ${HERE}/_next/static/CANARY.js:1:1`;
  assert.deepEqual(failed(thrown("Error", url, OURS), HERE), { what: "Error", where: "chunks/0a~b_c.js:1:234" });
  assert.deepEqual(failed(thrown("Error", `${url}\n    at g (${HERE}/_next/static/CANARY.js:1:1)`, OURS), HERE), { what: "Error", where: "chunks/0a~b_c.js:1:234" });
  assert.deepEqual(failed(thrown("Error", "see https://elsewhere.example/a.js:1:2", OURS), HERE), { what: "Error", where: "chunks/0a~b_c.js:1:234" });
  assert.equal(failed(thrown("Error", url), HERE), null);
  // Very many lines take no time.
  assert.deepEqual(failed(thrown("Error", "\n".repeat(200_000), OURS), HERE), { what: "Error", where: "chunks/0a~b_c.js:1:234" });
  // The message was changed after the error was made.
  assert.deepEqual(failed({ ...thrown("Error", url, OURS), message: "other" }, HERE), { what: "Error", where: "chunks/0a~b_c.js:1:234" });
});

test("nothing is told about what is not ours", () => {
  for (const what of [
    undefined, null, "CANARY", { name: "Error", message: "CANARY" },
    thrown("Error", "", "    at chrome-extension://abcdef/content.js:1:2", OURS),
    thrown("Error", "", "    at x (moz-extension://abc/content.js:1:2)", OURS),
    thrown("Error", "", "    at https://elsewhere.example/a.js:1:2", OURS),
    thrown("Error", "", `    at ${HERE}.elsewhere.example/_next/static/chunks/a.js:1:2`),
    { name: "Error", message: "", stack: `f@webkit-masked-url://hidden/:1:2\ng@${HERE}/_next/static/chunks/a.js:1:2` },
    { name: "Error", message: "", stack: `f@user-script:3:1:2\ng@${HERE}/_next/static/chunks/a.js:1:2` },
    thrown("AbortError", "", OURS),
    { get stack() { throw new Error("CANARY"); } },
  ]) assert.equal(failed(what, HERE), null);
});

test("an address is counted without a question in it and without the name of a reader's whiteboard", () => {
  assert.equal(bare(`${HERE}/library?q=CANARY#CANARY`), `${HERE}/library`);
  assert.equal(bare(`${HERE}/board/CANARY-0f2e`), `${HERE}/board/_`);
  assert.deepEqual(clean({ type: "event", url: `${HERE}/board/CANARY#x` }), { type: "event", url: `${HERE}/board/_` });
  assert.equal(bare(`${HERE}/read/dev.grp.cosets.lagrange.equal-cosets`), `${HERE}/read/dev.grp.cosets.lagrange.equal-cosets`);
});

test("the connector does not promise to tell of changes, so that nobody asks for it in vain", () => {
  const said = archeServer(null).server.getCapabilities();
  assert.equal(said.tools?.listChanged, false);
  assert.notEqual(said.resources?.listChanged, true);
});
