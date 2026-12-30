import assert from "node:assert/strict";
import { test } from "node:test";
import { orbit, perron, power, ratios, reach, read, shares, sum, times, wait, type Pattern } from "../../components/study/hands/lin-positive/positive.ts";

const near = (a: number, b: number, e = 1e-9) => assert.ok(Math.abs(a - b) < e, `${a} is not ${b}`);

test("the fraction tends to the square root of two from any beginning", () => {
  for (const x of [[17, 3], [1, 100]]) { const v = orbit([[1, 2], [1, 1]], x, 30).at(-1)!; near(v[0] / v[1], Math.SQRT2); }
  assert.deepEqual(orbit([[1, 2], [1, 1]], [17, 3], 8).at(-1), [12257, 8667]);
});

test("every guess encloses the Perron number", () => {
  for (let i = 1; i < 200; i++) {
    const c = Array.from({ length: 12 }, (_, k) => 1 + ((i * (k * k + 7) * 37 + k * 11) % 9));
    const m = [c.slice(0, 3), c.slice(3, 6), c.slice(6, 9)], r = ratios(m, c.slice(9)), p = perron(m);
    assert.ok(Math.min(...r) <= p + 1e-9 && p <= Math.max(...r) + 1e-9);
    const tr = m[0][0] + m[1][1] + m[2][2], minors = m[0][0] * m[1][1] - m[0][1] * m[1][0] + m[0][0] * m[2][2] - m[0][2] * m[2][0] + m[1][1] * m[2][2] - m[1][2] * m[2][1];
    const det = m[0][0] * (m[1][1] * m[2][2] - m[1][2] * m[2][1]) - m[0][1] * (m[1][0] * m[2][2] - m[1][2] * m[2][0]) + m[0][2] * (m[1][0] * m[2][1] - m[1][1] * m[2][0]);
    near(p ** 3 - tr * p * p + minors * p - det, 0, 1e-5);
  }
  near(perron([[0, 0, 6], [0.5, 0, 0], [0, 1 / 3, 0]]), 1);
});

test("the period and the first power without zeros, for all patterns with three places", () => {
  for (let c = 0; c < 512; c++) {
    const a: Pattern = [0, 1, 2].map((i) => [0, 1, 2].map((j) => Boolean((c >> (3 * i + j)) & 1)));
    const { all, period, first } = reach(a);
    assert.equal(first > 0, all && period === 1);
    if (first) { assert.ok(first <= 5); assert.ok(power(a, first).every((r) => r.every(Boolean))); assert.ok(first === 1 || !power(a, first - 1).every((r) => r.every(Boolean))); }
  }
  const w: Pattern = [[0, 0, 0, 1], [1, 0, 0, 1], [0, 1, 0, 0], [0, 0, 1, 0]].map((r) => r.map(Boolean));
  assert.equal(reach(w).first, 10);
});

test("the readers stay as many, and two beginnings come closer by the chance of staying", () => {
  const a: Pattern = [[0, 1, 1, 0], [0, 0, 1, 0], [1, 0, 0, 0], [0, 0, 0, 0]].map((r) => r.map(Boolean));
  let [p, q] = [[1, 0, 0, 0], [0, 0, 0, 1]];
  for (let k = 1; k < 20; k++) { [p, q] = [read(a, 0.85, p), read(a, 0.85, q)]; near(sum(p), 1); assert.ok(p.reduce((s, x, i) => s + Math.abs(x - q[i]), 0) <= 2 * 0.85 ** k + 1e-12); }
});

test("the timetable keeps four minutes, and the economy one half", () => {
  const b = [[2, 5], [3, 3]];
  assert.deepEqual(wait(b, [1, 0]), [5, 4]);
  assert.deepEqual(wait(b, wait(b, [0, 0])), [8, 8]);
  near(perron([[0.1, 0.2], [0.6, 0.2]]), 0.5);
  near(sum(shares(times(b, [1, 2]))), 1);
});
