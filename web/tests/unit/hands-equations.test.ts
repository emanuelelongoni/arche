import assert from "node:assert/strict";
import test from "node:test";
import { STEPS, angles, follows, rope, shot, tones } from "../../components/study/hands/ana-ends/rope.ts";
import { apart, bell, heat, total } from "../../components/study/hands/ana-spread/heat.ts";
import { height, left, lowest, share, silent, still } from "../../components/study/hands/ana-spread/string.ts";
import { amount, breaks, jumps, origin, start, value } from "../../components/study/hands/ana-spread/waves.ts";
import { heard, loud, type Point } from "../../components/study/hands/ana-spread/flash.ts";
import { above, shares, warmth } from "../../components/study/hands/ana-spread/plate.ts";
import { equal, forces, mean, rest, shadows } from "../../components/study/hands/ana-spread/charges.ts";
import { free, pays, price } from "../../components/study/hands/ana-laplace/streams.ts";
import { grown, parts, room } from "../../components/study/hands/ana-laplace/rooms.ts";
import { CYCLOID, G, HEIGHTS, falls, time } from "../../components/study/hands/ana-laplace/hill.ts";

const near = (x: number, y: number, e = 1e-6) => assert.ok(Math.abs(x - y) <= e, `${x} ${y}`);
const hanging = [0, 0.25, 0.5, 0.75, 1].map((x) => 1 / 7 + x);

test("the hanging rope: the numbers of the text", () => {
  const r = rope(hanging);
  near(r.green(1 / 7, 3 / 7), Math.log(2) / 3, 1e-4);
  near(r.area, 9 / 7 - 2 / Math.log(8), 1e-5);
  near(r.time, 2 * (Math.sqrt(8 / 7) - Math.sqrt(1 / 7)), 1e-5);
  tones(r.p, 4).forEach((l, i) => near(l, [5.035, 20.519, 46.346, 82.509][i], 1e-3));
});
test("other ropes: symmetry, the equation, the sum over the tones, the angle and the shot", () => {
  for (const knots of [[1, 1, 1, 1, 1], [1.5, 1, 0.15, 1, 1.5], [0.1, 0.4, 2, 0.3, 1.1]]) {
    const r = rope(knots);
    for (const x of [0.1, 0.35, 0.8]) for (const s of [0.2, 0.5, 0.9]) near(r.green(x, s), r.green(s, x), 1e-12);
    const all = tones(r.p, 30);
    // Beyond 30 the tones are nearly (nπ/τ)².
    const rest = Array.from({ length: 20000 }, (_, i) => (r.time / Math.PI / (i + 31)) ** 2).reduce((a, b) => a + b, 0);
    near(all.reduce((a, l) => a + 1 / l, 0) + rest, r.area, 3e-3 * r.area);
    for (const l of [3, 17, 60]) {
      const [a, s] = [angles(r.p, l), shot(r.p, l)];
      for (let i = 0; i <= STEPS; i += 50) near(Math.sin(a[i]) * s[i][0], Math.cos(a[i]) * s[i][1], 1e-3);
      const zeros = s.slice(1, -1).filter(([, u], i) => i && u * s[i][1] < 0).length;
      assert.equal(zeros, Math.ceil(a[STEPS] / Math.PI) - 1);
    }
  }
  tones(() => 1, 3).forEach((l, i) => near(l, ((i + 1) * Math.PI) ** 2, 1e-4));
  near(follows(1e-6, 0.01), 1 - Math.log(10001) / Math.log(1000001), 1e-12);
});
test("the plucked string: shares, silence, and the running halves", () => {
  for (let a = 1; a < 60; a++)
    for (let b = 1; b < 60; b++) assert.equal(silent(a, b), left(a, b, 60).length === 0);
  assert.deepEqual(lowest(20), [1, 3]);
  assert.ok(still(3, 20) && !still(2, 20));
  for (const [x, t] of [[0.5, 0.1], [0.3, 0.77], [0.9, 1.4]]) {
    let sum = 0;
    for (let n = 1; n < 4000; n++) sum += share(n, 20) * Math.cos(n * Math.PI * t) * Math.sin(n * Math.PI * x);
    near(sum, height(1 / 3, x, t), 1e-3);
    near(height(1 / 3, x, t + 1), -height(1 / 3, 1 - x, t), 1e-9);
  }
  near(height(1 / 3, 0.5, 0.1), 0.75);
});
test("heat in a few points", () => {
  near(apart([0, 0, 1, 0, 0], 0.3), 0);
  near(apart([0, 0.5, 0, 0.5, 0], 25) / bell(25, 0), 1 - Math.exp(-0.01), 1e-3);
  near(total([1, -1, 0]), 0);
  near(heat([0, 1, 0, 0, 0], -1, 2), bell(2, 0));
});
test("breaking waves: the balance, the first break, jumps that go down with the right speed", () => {
  const film = [1, 0];
  near(breaks(film)!, 1);
  near(value(film, 0.75, 0.5), 0.5);
  const [j] = jumps(film, 3, -1, 6);
  near(j.at, 2, 1e-6);
  assert.deepEqual([Math.round(j.from), Math.round(j.to)], [1, 0]);
  for (const f of [[0, 2, 0.5, 0.5, 0], [2, 1, 1, 0, 0], [0, 1, 1, 2, 2], [1, -1, 1, -1, 0]])
    for (const t of [0.3, 1.1, 2.4]) {
      const [a, b] = [-8, 14];
      let sum = 0;
      for (let i = 0; i < 40000; i++) sum += value(f, a + ((i + 0.5) * (b - a)) / 40000, t) * ((b - a) / 40000);
      const flow = (t * (start(f, -99) ** 2 - start(f, 99) ** 2)) / 2;
      near(sum, amount(f, b) - amount(f, a) + flow, 2e-3);
      const all = jumps(f, t, a, b);
      if (breaks(f) === null || t < breaks(f)!) assert.equal(all.length, 0);
      for (const q of all) {
        assert.ok(q.from > q.to);
        const later = jumps(f, t + 1e-3, a, b).find((o) => Math.abs(o.at - q.at) < 5e-3);
        if (later) near((later.at - q.at) / 1e-3, (q.from + q.to) / 2, 2e-2);
      }
      let y = -Infinity;
      for (let x = a; x < b; x += 0.05) {
        const o = origin(f, x, t);
        assert.ok(o >= y - 1e-9);
        y = o;
      }
    }
});
test("thunder: first and last moment, and nothing outside of them", () => {
  const up: Point[] = [[1, 0], [1, 3]];
  const [a, b] = heard(up, [0, 0]);
  near(a, 3);
  near(b, 3 * Math.sqrt(10));
  loud(up, [0, 0], 0.5, 40).forEach((v, i) => assert.equal(v > 0, i >= 6 && i < 19));
});
test("the square plate: four shares with the sum 1, averages, and the middle", () => {
  for (const [x, y] of [[0.5, 0.5], [0.2, 0.7], [0.06, 0.94], [0.9, 0.4]]) near(shares(x, y).reduce((a, b) => a + b), 1, 2e-2);
  shares(0.5, 0.5).forEach((s) => near(s, 0.25));
  near(warmth([100, 0, 40, 20], 0.5, 0.5), 40, 1e-6);
  let sum = 0;
  for (let i = 0; i < 360; i++) sum += above(0.4 + 0.3 * Math.cos((i * Math.PI) / 180), 0.45 + 0.3 * Math.sin((i * Math.PI) / 180)) / 360;
  near(sum, above(0.4, 0.45), 1e-6);
});
test("charges: at rest no force is left, and no other place has a larger mean distance", () => {
  near(rest(4)[2], 1 / Math.sqrt(5), 1e-12);
  for (let n = 3; n <= 9; n++) {
    const x = rest(n);
    forces(x).slice(1, -1).forEach((f) => near(f, 0, 1e-8));
    assert.ok(x.every((v, i) => !i || v > x[i - 1]));
    assert.ok(mean(x) >= mean(shadows(n)) - 1e-12 && mean(x) >= mean(equal(n)) - 1e-12);
  }
});
test("streams with the price 0 at chosen rates", () => {
  const a = free([1, 2]);
  near(a[1] / a[0], -6);
  near(a[2] / a[0], 6);
  for (const rates of [[], [0.5], [0.3, 1.1, 2.6, 3]]) {
    const s = free(rates);
    rates.forEach((p) => near(price(s, p), 0));
    let sum = 0;
    for (let i = 0; i < 40000; i++) sum += Math.exp(-0.7 * (i + 0.5) * 1e-3) * pays(s, (i + 0.5) * 1e-3) * 1e-3;
    near(sum, price(s, 0.7), 1e-5);
  }
});
test("rooms and echoes", () => {
  assert.deepEqual(room([1, 0, 0.5], [2, 4]), [2, 4, 1, 2]);
  const [k, u] = [[1, 0.5, 0, 0.25], [2, 0, 3, 1]];
  room(k, u).forEach((v, n) => near(v, parts(k, u, n).reduce((s, p) => s + p.u * p.k, 0)));
  // Take the echo away from a recording with alternating errors.
  const [c, d] = [0.8, 3];
  const wrong = Array.from({ length: 30 }, (_, n) => (n % d ? 0 : (-1) ** (n / d)));
  const out: number[] = [];
  wrong.forEach((v, n) => out.push(v - c * (out[n - d] ?? 0)));
  near(Math.abs(out[27]), grown(c, 9));
});
test("the time of the way down: free fall, a straight slope, and nearly equal times on the cycloid", () => {
  const flat = HEIGHTS.map(() => 0);
  for (const h of [0.05, 0.4, 1]) near(time(flat, h), falls(h));
  const slope = HEIGHTS.map((y) => 2 * y);
  near(time(slope, 1) / time(slope, 0.25), 2);
  const t = [0.1, 0.25, 0.5, 0.75, 1].map((h) => time(CYCLOID, h));
  t.forEach((v) => near(v, Math.PI * Math.sqrt(0.5 / G), 0.02));
});
