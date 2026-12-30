import assert from "node:assert/strict";
import test from "node:test";
import { PAIRS, apart } from "../../components/study/hands/top-functions/coordinates.ts";
import { depths, mean, shares } from "../../components/study/hands/top-functions/depths.ts";
import { PLACES, WEIGHTS, total } from "../../components/study/hands/top-functions/far.ts";
import { height, lines } from "../../components/study/hands/top-functions/lines.ts";
import { SETS, belongs } from "../../components/study/hands/top-functions/nearest.ts";
import { GIVEN, N, after, inside } from "../../components/study/hands/top-functions/rounds.ts";

const near = (a: number, b: number, e = 1e-9) => assert.ok(Math.abs(a - b) <= e, `${a} and ${b}`);

test("contour lines are nested, and the height lies between the two next to a point", () => {
  for (const q of [0.2, 0.5, 0.75])
    for (const n of [1, 3, 5]) {
      const p = lines(n, q);
      assert.equal(p.length, 2 ** n + 1);
      assert.ok(p.every((x, i) => i === 0 || p[i - 1] < x));
      for (const x of [0.1, 0.33, 0.9]) {
        const k = height(n, q, x) * 2 ** n;
        assert.ok(p[k - 1] <= x && x < p[k]);
      }
    }
  assert.deepEqual(lines(2, 0.5), [0, 0.25, 0.5, 0.75, 1]);
});

test("the circle and the half circle tell all points apart, and the eight does not", () => {
  near(apart(2, 0, Math.PI), 0);
  for (let i = 1; i < 100; i++) assert.ok(apart(0, 0, (i * Math.PI) / 50) > 0.01 && apart(1, 0, (i * Math.PI) / 50) > 0.01);
  assert.ok(apart(0, 0, 6.28) < 0.01 && apart(1, 0, 6.28) > 1.9);
  assert.equal(PAIRS.length, 3);
});

test("the later places add what is left of the whole sum", () => {
  const all = Array.from({ length: PLACES }, () => true);
  near(total(0, all) + WEIGHTS[0].rest, 1);
  near(total(1, all) + WEIGHTS[1].rest, Math.PI ** 2 / 6);
  let far = 0;
  for (let n = 200000; n > PLACES; n--) far += 1 / n ** 2;
  near(far, WEIGHTS[1].rest, 1e-5);
  near(total(0, all.map((_, i) => i > 2)), 1 / 8 - 2 ** -PLACES);
});

test("after n rounds the error on the set is at most two thirds to the power n, and the sum stays within the bounds", () => {
  for (let g = 0; g < GIVEN.length; g++)
    for (const n of [0, 1, 2, 3, 5, 12]) {
      const sum = after(g, n);
      for (let i = 0; i <= N; i++) {
        assert.ok(Math.abs(sum[i]) <= 1 + 1e-9);
        if (inside(i)) assert.ok(Math.abs(GIVEN[g].at(i / N) - sum[i]) <= (2 / 3) ** n + 1e-9, `${GIVEN[g].name}, ${n}, ${i}`);
      }
    }
});

test("the weights add up to one, and only the cut ones end before the border", () => {
  for (let i = -50; i <= 350; i++)
    for (const cut of [true, false]) {
      const w = shares(i / 100, cut);
      near(w.reduce((a, b) => a + b, 0), 1);
      depths(i / 100).forEach((d, k) => d === 0 && assert.equal(w[k], 0));
    }
  near(shares(0.4, true)[0], 3 / 4);
  near(shares(0.4, true)[1], 1 / 4);
  for (const x of [0.01, 0.2, 0.33]) assert.equal(mean(x, true), 0);
  near(mean(0.001, false), 1, 1e-6);
  assert.equal(mean(0, false), 0);
});

test("the distance from a set is 0 exactly at the points that it touches", () => {
  const touched = [(x: number) => x === 0.3 || x === 0.8, (x: number) => x >= 0.4 && x <= 0.7, (x: number) => x === 0 || belongs(2, x)];
  SETS.forEach((s, k) => {
    for (let i = 0; i <= 100; i++) assert.equal(s.far(i / 100) < 1e-9, touched[k](i / 100), `${s.name}, ${i}`);
    for (let i = 0; i <= 100; i++) if (s.dots.length) near(s.far(i / 100), Math.min(k === 2 && i === 0 ? 0 : Infinity, ...s.dots.map((d) => Math.abs(d - i / 100))));
  });
});
