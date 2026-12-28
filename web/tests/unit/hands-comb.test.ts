import assert from "node:assert/strict";
import test from "node:test";
import { means, run, weight } from "../../components/study/hands/prob-walks/crowd.ts";

test("a small height, worked out by hand", () => {
  // From the height 1 there is one step. Both go up with the chance 1/4 and are together at 2.
  assert.deepEqual(means(1), { meetings: 1.25, weight: 1.125 });
});

test("up to the height 40 the number of meetings grows like the height, and the weight stays", () => {
  let before = 0;
  for (let h = 1; h <= 40; h++) {
    const { meetings, weight: w } = means(h);
    assert.ok(meetings > Math.max(h, before) && meetings < 1.3 * h, `meetings at ${h}: ${meetings}`);
    assert.ok(w > 1.1 && w < 1.16, `weight at ${h}: ${w}`);
    before = meetings;
  }
});

test("a run stops at the avenue or after h² steps, and its meetings are where both are", () => {
  for (const h of [1, 2, 7, 20])
    for (let seed = 1; seed <= 50; seed++) {
      const { a, b, met } = run(h, seed);
      assert.ok(a.length === b.length && a.length <= h * h + 1);
      assert.ok(a.length === h * h + 1 || !a.at(-1) || !b.at(-1));
      assert.ok(a.slice(0, -1).every(Boolean) && b.slice(0, -1).every(Boolean));
      assert.deepEqual(met, a.flatMap((k, m) => (k && k === b[m] ? [m] : [])));
    }
});

test("many runs have about the means that were calculated", () => {
  const runs = Array.from({ length: 20000 }, (_, i) => run(5, i + 1));
  const mean = (f: (r: (typeof runs)[0]) => number) => runs.reduce((s, r) => s + f(r), 0) / runs.length;
  assert.ok(Math.abs(mean((r) => r.met.length) - means(5).meetings) < 0.15);
  assert.ok(Math.abs(mean(weight) - means(5).weight) < 0.04);
});
