import assert from "node:assert/strict";
import test from "node:test";
import { DIRECTIONS, dot, excursion, lines, mean, ripple, shares, slopes, tyre, width, wire, type Ring } from "../../components/study/hands/geo-ripples/ripples.ts";

const near = (a: number, b: number, e: number, m = "") => assert.ok(Math.abs(a - b) <= e, `${m} ${a} ${b}`);

test("the width of the swing: the mean agrees with the series of the Bessel function, and the bounds of the proof hold", () => {
  const series = (a: number) => Array.from({ length: 30 }, (_, k) => k).reduce(([sum, term], k) => [sum + term, (-term * a * a) / 4 / (k + 1) ** 2], [0, 1])[0];
  for (let a = 0; a <= 3.14; a += 0.02) near(mean(a), series(a), 1e-12);
  assert.ok(mean(Math.PI) < 0);
  assert.ok(width(1) < 1e-6);
  for (const r of [1.001, 1.05, 1.5, 2, 3, 20]) {
    const a = width(r);
    near(r * mean(a), 1, 1e-9);
    assert.ok(a * a <= Math.PI ** 2 * (1 - 1 / r));
    for (let s = 0; s < 1; s += 0.01) {
      const t = a * Math.cos(2 * Math.PI * s);
      assert.ok((r * Math.cos(t) - 1) ** 2 + (r * Math.sin(t)) ** 2 <= 6 * (r * r - 1));
    }
    const [x, y] = excursion(r, 48).at(-1)!;
    near(Math.hypot(x, y), 0, 1e-6);
  }
});

test("a rippled wire: near to the circle, and as long as wanted", () => {
  for (const r of [1.05, 2, 3])
    for (const n of [10, 40, 160]) {
      const { points, far, length } = wire(n, r, 400);
      near(length, r, 0.1 / n, `${n} ripples, ${r} times`);
      for (const [x, y] of points) assert.ok(Math.abs(Math.hypot(x, y) - 1) <= far + 1e-12);
      near(far, wire(1, r, 400).far / n, 1e-9);
    }
  near(wire(40, 1).far, 0, 1e-6);
});

const metric = (ring: Ring, i: number, j: number) => {
  const [a, b] = slopes(ring, i, j);
  return [dot(a, a), dot(a, b), dot(b, b)];
};

test("what is missing is the sum of the three squares, and near the identity each share is positive", () => {
  for (let a = -3; a <= 3; a++)
    for (let b = -3; b <= 3; b++)
      for (let d = -3; d <= 3; d++) {
        const s = shares(a, b, d);
        const sum = (x: number, y: number) => DIRECTIONS.reduce((t, p, i) => t + s[i] * p[x] * p[y], 0);
        assert.deepEqual([sum(0, 0), sum(0, 1), sum(1, 1)], [a, b, d]);
      }
  for (const a of [0.75, 1.25]) for (const b of [-0.25, 0.25]) for (const d of [0.75, 1.25]) assert.ok(shares(a, b, d).every((x) => x > 0));
});

test("one set of ripples adds ρ(p·w)² to the squares of lengths, and twice as many ripples halve the error", () => {
  const ring = tyre(384, 768, 0.02, 0.01);
  for (const p of DIRECTIONS) {
    const errors = [6, 12].map((n) => {
      const next = ripple(ring, p, n, () => 0.02);
      let worst = 0;
      for (let i = 0; i < 384; i += 5)
        for (let j = 0; j < 768; j += 7) {
          const [g, h] = [metric(ring, i, j), metric(next, i, j)];
          [p[0] * p[0], p[0] * p[1], p[1] * p[1]].forEach((q, k) => (worst = Math.max(worst, Math.abs(h[k] - g[k] - 0.02 * q))));
        }
      return worst;
    });
    assert.ok(errors[1] < 0.6 * errors[0] && errors[1] < 0.02, `${p}: ${errors}`);
  }
});

test("the ring of the page: what its sentences say about the two kinds of lines", () => {
  const share = (i: number) => (E: number, F: number, G: number) => 0.9 * shares(1 - E, -F, 1 - G)[i];
  const bare = tyre(600, 480, 0.09, 0.04);
  const one = ripple(bare, DIRECTIONS[0], 12, share(0));
  const two = ripple(one, DIRECTIONS[1], 24, share(1));
  const [a, b, c] = [bare, one, two].map(lines);
  near(a.hole[0], 2 * Math.PI * 0.05, 1e-3);
  near(a.hole[1], 2 * Math.PI * 0.13, 1e-3);
  near(a.tube[0], 2 * Math.PI * 0.04, 1e-3);
  assert.ok(b.hole[0] > a.hole[1] && b.hole[1] < 1);
  // Around the tube the first ripples change the mean by little.
  const all = (r: Ring) => Array.from({ length: r.nu }, (_, i) => Array.from({ length: r.nv }, (_, j) => Math.sqrt(metric(r, i, j)[2])).reduce((x, y) => x + y) / r.nv).reduce((x, y) => x + y) / r.nu;
  near(all(one), all(bare), 0.02);
  assert.ok(c.hole[0] > b.hole[1] && c.tube[0] > b.tube[1] && c.hole[1] < 1 && c.tube[1] < 1);
});
