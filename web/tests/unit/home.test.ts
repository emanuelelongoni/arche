import assert from "node:assert/strict";
import { test } from "node:test";
import { near } from "../../lib/study/near.ts";
import type { Station } from "../../lib/study/path.ts";
import { begun, FIRST_LOOK } from "../../lib/study/trail.ts";

const kept = (x: Record<string, unknown>) => ({ getItem: (k: string) => (k in x ? JSON.stringify(x[k]) : null) });
const step = { href: "/read/a", title: "a", at: 1 };

test("a visitor is somebody who has said and answered nothing, and read at most two pages", () => {
  assert.equal(begun(kept({}), ""), false);
  assert.equal(begun(kept({ "arche-trail": [step, step], "arche-drills": { v: 1, log: [] } }), ""), false);
  assert.equal(begun(kept({ "arche-trail": [step, step, step] }), ""), true);
  assert.equal(begun(kept({ "arche-drills": { v: 1, log: [{}] } }), ""), true);
  assert.equal(begun(kept({ "arche-next": { v: 1 } }), ""), true);
  assert.equal(begun(kept({}), ".someone"), true);
});
test("the line that runs before the page is drawn agrees", () => {
  const run = (x: Record<string, unknown>) => {
    const dataset: Record<string, string> = {};
    new Function("localStorage", "document", FIRST_LOOK)(kept(x), { documentElement: { dataset } });
    return "begun" in dataset;
  };
  assert.equal(run({}), false);
  assert.equal(run({ "arche-trail": [step, step, step] }), true);
  assert.equal(run({ "arche-reader": { id: "x", email: "y" } }), true);
});

const line = (behind: number, ahead: number) => Array.from({ length: behind + ahead }, (_, i) => ({ id: `s${i}`, state: i < behind ? "behind" : i === behind ? "now" : "ahead" })) as unknown as Station[];
const drawn = (l: Station[]) => {
  const { shown, between } = near(l);
  return [shown.map((s) => s.id.slice(1)).join(" "), between];
};
test("the front page shows where one is on the path, what comes next, and the goal", () => {
  assert.deepEqual(drawn(line(2, 7)), ["1 2 3 4 8", 3]);
  assert.deepEqual(drawn(line(0, 9)), ["0 1 2 8", 5]);
  assert.deepEqual(drawn(line(2, 5)), ["1 2 3 4 5 6", 0]);
  assert.deepEqual(drawn(line(1, 1)), ["0 1", 0]);
  assert.deepEqual(drawn(line(2, 0)), ["0 1", 0]);
});
