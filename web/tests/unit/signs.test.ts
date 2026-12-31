import assert from "node:assert/strict";
import test from "node:test";
import { inTurn, leadOf, shows, signOf } from "../../lib/study/signs.ts";

const signs = (...all: [string, unknown][]) => all.map(([of, raw]) => ({ of, sign: signOf(raw) }));

test("a wrong answer shows a mistake only where the file says so", () => {
  assert.equal(shows(undefined, 1), null);
  assert.equal(shows([{ of: "a", sign: { rows: { 1: 0.5 } } }], ["3", "1/2"]), "a");
  assert.equal(shows(signs(["a", [1, 3]]), 1), "a");
  assert.equal(shows(signs(["a", [1, 3]]), 2), null);
  assert.equal(shows(signs(["a", [1, 3]]), [0, 3]), "a");
  assert.equal(shows(signs(["a", true]), 0), "a");
  assert.equal(shows(signs(["a", true]), 1), null);
  assert.equal(shows(signs(["a", false]), 1), "a");
  assert.equal(shows(signs(["a", [1]]), null), null);
});

test("options that were left out can be a sign, if these and no others were marked", () => {
  const s = signs(["a", { exactly: [4] }]);
  assert.equal(shows(s, [4]), "a");
  assert.equal(shows(s, [1, 4]), null);
  assert.equal(shows(s, []), null);
});

test("of several mistakes the one with the most signs is named", () => {
  const s = signs(["a", { 0: 3, 1: 1 }], ["b", { 2: 2, 3: 3 }]);
  assert.equal(shows(s, [3, 4, 3, 0]), "a");
  assert.equal(shows(s, [3, 4, 2, 3]), "b");
  assert.equal(shows(s, [3, 4, 2, 0]), "a");
  assert.equal(shows(s, [6, 4, 0, 0]), null);
});

test("a question from another page comes first, and one already answered last", () => {
  const ask = ["r/1", "r/2", "s/1", "t/1"].map((id) => ({ id }));
  const order = (from: string, ...answered: string[]) => inTurn(ask, from, new Set(answered)).map((q) => q.id);
  assert.deepEqual(order("r/1"), ["s/1", "t/1", "r/2"]);
  assert.deepEqual(order("r/9", "s/1"), ["t/1", "r/1", "r/2", "s/1"]);
});

test("a question that uses an idea of its own page waits until the reader has been there or stands above it", () => {
  const ask = [{ id: "r/1" }, { id: "s/1", after: ["t"] }];
  const order = (from: string, ...answered: string[]) => inTurn(ask, from, new Set(answered)).map((q) => q.id);
  assert.deepEqual(order("q/1"), ["r/1"]);
  assert.deepEqual(order("t/1"), ["r/1", "s/1"]);
  assert.deepEqual(order("q/1", "s/9"), ["r/1", "s/1"]);
  assert.deepEqual(order("r/1"), []);
});

test("a page leads back to what it stands on, else to itself, and not to what comes after it", () => {
  const earlier = [
    { id: "a", under: ["b", "c"] },
    { id: "b", under: ["c"] },
  ];
  assert.equal(leadOf(earlier, "c").id, "a");
  assert.equal(leadOf(earlier, "b").id, "a");
  assert.equal(leadOf(earlier, "a").id, "a");
  assert.equal(leadOf([earlier[1]], "z").id, "b");
});
