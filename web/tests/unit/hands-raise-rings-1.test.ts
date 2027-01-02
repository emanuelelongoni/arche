import assert from "node:assert/strict";
import test from "node:test";
import { becomes, formula, run, said, same, type G, type Step } from "../../components/study/hands/ring-quotient/two-runs.ts";

const STEPS: Step[] = ["plus", "minus", "turn", "up", "down"];
/** All calculations with at most n steps. */
const upToSteps = (n: number): Step[][] => (n ? [[], ...upToSteps(n - 1).flatMap((c) => STEPS.map((s) => [s, ...c]))] : [[]]);
const times = ([a, b]: G, [c, d]: G): G => [a * c - b * d, a * d + b * c];

test("the two runs of a calculation differ by a multiple of i − n", () => {
  const reached = new Map<number, Set<string>>();
  for (let n = -3; n <= 3; n++) {
    const x: G = [-n, 1];
    const seen = new Set<string>();
    for (const c of upToSteps(5)) {
      const [z, w] = [run(c, x), run(c, [0, 0])];
      const d: G = [z[0] - w[0], z[1] - w[1]];
      // (a + bi)/(i − n) = (a + bi)(−n − i)/(n² + 1)
      const q = times(d, [-n, -1]);
      assert.ok(q.every((v) => v % (n * n + 1) === 0));
      assert.equal(becomes(z, n), becomes(w, n));
      if (same(w, [0, 0])) seen.add(z.join());
    }
    reached.set(n, seen);
  }
  assert.ok(reached.get(2)!.has("5,0"));
  for (const [n, seen] of reached) assert.equal(seen.has("1,0"), n === 0);
});

test("i becomes n, and products are respected", () => {
  for (let n = -3; n <= 3; n++)
    for (let a = -3; a <= 3; a++)
      for (let b = -3; b <= 3; b++)
        for (const w of [[2, 1], [-1, 3], [0, -2]] as G[]) assert.equal(becomes(times([a, b], w), n), (becomes([a, b], n) * becomes(w, n)) % (n * n + 1));
});

test("the formula means what was calculated", () => {
  // Read the formula as a program for a number in the place of x and of i: integers respect the same laws except i² = −1.
  const value = (c: Step[], x: number, i: number) => c.reduce((v, s) => ({ plus: v + x, minus: v - x, turn: v * i, up: v + 1, down: v - 1 })[s], 0);
  for (const c of upToSteps(5)) {
    const read = new Function("x", "i", `return ${formula(c).replaceAll("−", "-").replaceAll("·", "*")}`) as (x: number, i: number) => number;
    assert.equal(read(7, 11) + 0, value(c, 7, 11) + 0, formula(c));
  }
  assert.equal(formula(["minus", "turn", "minus", "minus"]), "(−x) · i − x − x");
  assert.equal(formula([]), "0");
});

test("a number in words", () => {
  assert.deepEqual(([[0, 0], [1, 0], [0, 1], [0, -1], [-2, 1], [3, -4]] as G[]).map(said), ["0", "1", "i", "−i", "−2 + i", "3 − 4i"]);
});
