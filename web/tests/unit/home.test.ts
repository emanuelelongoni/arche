import assert from "node:assert/strict";
import { test } from "node:test";
import { begun, DOOR, FIRST_LOOK, usual } from "../../lib/study/trail.ts";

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
test("their own work comes first for whoever has an account or has said what they study, until they choose otherwise", () => {
  const door = (x: Record<string, unknown>, chosen?: string) => {
    const dataset: Record<string, string> = {};
    const { getItem } = kept(x);
    new Function("localStorage", "document", FIRST_LOOK)({ getItem: (k: string) => (k === DOOR && chosen ? chosen : getItem(k)) }, { documentElement: { dataset } });
    return dataset.door;
  };
  assert.equal(door({}), "day");
  assert.equal(door({ "arche-trail": [step, step, step] }), "day");
  assert.equal(door({ "arche-next": { v: 1 } }), "work");
  assert.equal(door({ "arche-reader": { id: "x", email: "y" } }), "work");
  assert.equal(door({ "arche-next": { v: 1 } }, "day"), "day");
  assert.equal(usual(kept({ "arche-next": { v: 1 } }), ""), "work");
});
