import assert from "node:assert/strict";
import { test } from "node:test";
import type { Belief } from "../../lib/study/known.ts";
import type { NextData } from "../../lib/study/next.ts";
import { wayOf } from "../../lib/study/stations.ts";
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

/** Ten inquiries of one reading each, each on the one before. */
const chain = {
  readings: Array.from({ length: 10 }, (_, i) => ({ inquiry: `q${i}`, needs: i ? [i - 1] : [] })),
  inquiries: Array.from({ length: 10 }, (_, i) => ({ id: `q${i}`, title: `Q${i}` })),
} as unknown as NextData;
const held = (n: number) => ({ held: chain.readings.map((_, i) => (i < n ? 0.95 : 0.1)) }) as Belief;
const drawn = (w: ReturnType<typeof wayOf>) => w!.stations.map((s) => `${s.id} ${s.state}`);

test("the way has at most seven stations: two behind, the next one, and the goal at its end", () => {
  assert.equal(wayOf(chain, held(4), { goal: null }), null);
  assert.deepEqual(drawn(wayOf(chain, held(4), { goal: "q9" }, 4)), ["q2 behind", "q3 behind", "q4 now", "q5 ahead", "q6 ahead", "q7 ahead", "q9 ahead"]);
  assert.deepEqual(drawn(wayOf(chain, held(0), { goal: "q2" })), ["q0 now", "q1 ahead", "q2 ahead"]);
  assert.deepEqual(drawn(wayOf(chain, held(2), { goal: "q2" })), ["q0 behind", "q1 behind", "q2 now"]);
});
