import assert from "node:assert/strict";
import test from "node:test";
import { cheapest, energy } from "../../components/study/hands/prob-statistics/hills.ts";
import { density, gain, losesFar, turn } from "../../components/study/hands/prob-statistics/winds.ts";

const near = (x: number, y: number, e = 1e-6) => assert.ok(Math.abs(x - y) <= e, `${x} is not near ${y}`);
const D = [1, 2, 3] as const;

/** Trapezoid rule in one variable. */
const integral = (f: (x: number) => number, from: number, to: number, n: number) => {
  let s = (f(from) + f(to)) / 2;
  for (let i = 1; i < n; i++) s += f(from + ((to - from) * i) / n);
  return (s * (to - from)) / n;
};

test("the density of the length has the integral 1 and the mean square t² + d", () => {
  for (const d of D)
    for (const t of [0, 0.3, 2, 7, 12]) {
      near(integral((x) => density(d, t, x), 0, t + 10, 4000), 1, 1e-5);
      near(integral((x) => x * x * density(d, t, x), 0, t + 10, 4000), t * t + d, 1e-4);
    }
});

test("the gain is d minus the mean squared error, worked out from the definition in one and two dimensions", () => {
  const bell = (z: number) => Math.exp((-z * z) / 2) / Math.sqrt(2 * Math.PI);
  for (const [a, b, t] of [[1, 2, 0], [2.5, 1, 1.5], [0.5, 9, 4]]) {
    const line = integral((z) => bell(z) * (z - (a * (t + z)) / (b + (t + z) ** 2)) ** 2, -9, 9, 2000);
    near(gain(1, a, b, t), 1 - line, 5e-6);
    const plane = integral((y) => integral((z) => {
      const k = a / (b + (t + z) ** 2 + y * y);
      return bell(z) * bell(y) * ((z - k * (t + z)) ** 2 + (y - k * y) ** 2);
    }, -8, 8, 300), -8, 8, 300);
    near(gain(2, a, b, t), 2 - plane, 5e-6);
  }
});

test("every wind of the tool: one change from gain to loss, inside the picture, or none", () => {
  for (const d of D)
    for (let a = 0.5; a <= 3; a += 0.5)
      for (let b = 1; b <= 9; b++) {
        const at = turn(d, a, b);
        assert.equal(at === null, d === 3 && a <= 2);
        assert.equal(losesFar(d, a), at !== null);
        for (let t = 0; t <= 12; t += 0.75) {
          const g = gain(d, a, b, t);
          if (at === null || t < at - 1e-6) assert.ok(g > 0, `${d} ${a} ${b} ${t}`);
          if (at !== null && t > at + 1e-6) assert.ok(g < 0, `${d} ${a} ${b} ${t}`);
        }
        if (at !== null) assert.ok(at < 12);
      }
});

test("the price of a hill is the integral of its squared slope, and the three cheapest ones", () => {
  const h = [1, 0.9, 0.4, 0.4, 0.1, 0.05, 0];
  const slope = (t: number) => (t < 1 || t >= 64 ? 0 : (h[Math.floor(Math.log2(t) + 1e-12) + 1] - h[Math.floor(Math.log2(t) + 1e-12)]) / 2 ** Math.floor(Math.log2(t) + 1e-12));
  const ground = [() => 2, (t: number) => 2 * Math.PI * t, (t: number) => 4 * Math.PI * t * t];
  for (const d of D) {
    let sum = 0;
    for (let j = 0; j < 6; j++) sum += integral((t) => slope(1.5 * 2 ** j) ** 2 * ground[d - 1](t), 2 ** j, 2 ** (j + 1), 2000);
    near(energy(d, h), sum, 1e-4);
  }
  near(energy(1, cheapest(1, 6)), 2 / 63);
  near(energy(2, cheapest(2, 6)), Math.PI / 2);
  near(energy(3, cheapest(3, 6)), (28 * Math.PI) / 3 / (2 - 2 ** -5));
  for (const d of D)
    for (let j = 1; j < 6; j++)
      for (const e of [-0.01, 0.01]) assert.ok(energy(d, cheapest(d, 6).map((v, i) => (i === j ? v + e : v))) > energy(d, cheapest(d, 6)));
  for (let k = 1; k < 40; k++) assert.ok(energy(3, cheapest(3, k)) > 4 * Math.PI);
});
