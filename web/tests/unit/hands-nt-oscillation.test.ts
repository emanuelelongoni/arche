import assert from "node:assert/strict";
import test from "node:test";
import { height, lift, next, off } from "../../components/study/hands/nt-oscillation/waves.ts";
import { ZEROS } from "../../components/study/hands/nt-oscillation/zeros.ts";

test("the zeros stand in order, and their number up to a height fits the known formula", () => {
  assert.equal(ZEROS.length, 300);
  ZEROS.forEach((g, i) => i && assert.ok(g > ZEROS[i - 1]));
  // N(T) = T/2π ln(T/2πe) + 7/8 + a small error
  for (const n of [50, 100, 200, 299]) {
    const T = (ZEROS[n - 1] + ZEROS[n]) / 2 / (2 * Math.PI);
    assert.ok(Math.abs(T * Math.log(T / Math.E) + 7 / 8 - n) < 1.2);
  }
});

test("twenty waves are too few for the drift, and twenty-one could do it", () => {
  const sum = (n: number) => ZEROS.slice(0, n).reduce((s, g) => s + height(g), 0);
  assert.ok(sum(20) < 1 && sum(21) > 1);
});

test("the lift is minus twice the real part of the sum of e^(iγu)/ρ", () => {
  for (const u of [-0.3, -0.01, 0, 0.2, 7])
    for (const n of [1, 4, 40]) {
      const real = ZEROS.slice(0, n).reduce((s, g) => s + (0.5 * Math.cos(g * u) + g * Math.sin(g * u)) / (0.25 + g * g), 0);
      assert.ok(Math.abs(lift(n, u) + 2 * real) < 1e-9);
    }
});

test("the first return is the first one, compared with a fine grid of times", () => {
  for (const k of [1, 2, 3, 4, 5]) {
    const [w, end] = next(k, 0.3)!;
    const back = (u: number) => ZEROS.slice(0, k).every((g) => Math.abs(off(g, u)) <= 0.1);
    assert.ok(back((w + end) / 2));
    for (let u = 0.3; u < w - 1e-6; u += 0.0005) assert.ok(!back(u), `${k} waves are back at ${u}, before ${w}`);
  }
  assert.ok(next(7, 0.3)![0] > 900);
  assert.equal(next(7, 0.3, 0.1, 500), null);
});

test("a rough return changes the sum by no more than the pause says", () => {
  const [w] = next(4, 0.3)!;
  const all = ZEROS.slice(0, 4).reduce((s, g) => s + height(g), 0);
  for (let v = -0.4; v < 0.4; v += 0.01) assert.ok(Math.abs(lift(4, w + v) - lift(4, v)) <= 2 * Math.PI * 0.1 * all + 1e-9);
});
