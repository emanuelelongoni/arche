import assert from "node:assert/strict";
import test from "node:test";
import { SETS, boxes, known, unseen, unweighed } from "../../components/study/hands/ana-measure/boxes.ts";
import { without } from "../../components/study/hands/ana-measure/corner.ts";
import { chance, logRatio } from "../../components/study/hands/ana-measure/coin.ts";
import { ACCURACY, late, value, type Kind } from "../../components/study/hands/ana-measure/late.ts";
import { STRIPS, common, crowded } from "../../components/study/hands/ana-length/strips.ts";
import { CAT, area } from "../../components/study/hands/ana-lebesgue/shapes.ts";
import { DUSTS, before, edge, gaps, grain, part } from "../../components/study/hands/ana-lebesgue/dust.ts";
import { at, shade, ways } from "../../components/study/hands/ana-lebesgue/sun.ts";
import { GRAINS, dense, within } from "../../components/study/hands/ana-lebesgue/seed.ts";
import { area as blockArea, senses, smallCaps, where, type Block, type Place } from "../../components/study/hands/ana-integrate/senses.ts";
import { exponent, pieces, starts } from "../../components/study/hands/ana-fractals/copies.ts";
import { corners, cutsAt, shadow } from "../../components/study/hands/ana-fractals/light.ts";
import { send } from "../../components/study/hands/lin-svd/plane.ts";

const near = (a: number, b: number, by = 1e-6) => assert.ok(Math.abs(a - b) <= by, `${a} is not ${b}`);
const range = (n: number) => Array.from({ length: n }, (_, i) => i);
const mod = (n: number, m: number) => ((n % m) + m) % m;

test("boxes: a set is known exactly if no unseen move changes it, for every choice of weighings", () => {
  const moves = range(3 ** 4).map((k) => range(4).map((i) => (Math.floor(k / 3 ** i) % 3) - 1));
  const weight = (v: number[], s: number) => boxes(s).reduce((a, i) => a + v[i], 0);
  for (let k = 0; k < 2 ** 14; k++) {
    const weighed = SETS.filter((_, i) => (k >> i) & 1);
    // Moves with entries -1, 0, 1 are enough here, except for one and two units, which the list of v and 2v - w covers.
    const quiet = moves.filter((v) => weight(v, 15) === 0 && weighed.every((s) => weight(v, s) === 0));
    const v = unseen(weighed);
    if (v) for (const s of [15, ...weighed]) near(weight(v, s), 0, 1e-12);
    if (quiet.some((q) => q.some(Boolean))) assert.ok(v);
    for (const s of SETS) {
      if (quiet.some((q) => weight(q, s) !== 0)) assert.equal(known(weighed, s), false);
      if (known(weighed, s) && v) near(weight(v, s), 0, 1e-12);
    }
    assert.equal(v === null, SETS.every((s) => known(weighed, s)));
    // The theorem: with common parts, everything made from the weighed sets is known.
    if (!unweighed(weighed)) for (const a of weighed) for (const b of weighed) for (const s of [a | b, 15 ^ a, a & ~b]) if (s && s !== 15) assert.ok(known(weighed, s));
  }
});

test("the square without a corner: the formula agrees with sums, and depends on the shape only", () => {
  const inner = (x: number, from: number) => 1 / (x * x + 1) - (from ? from / (x * x + from * from) : 0);
  const sum = (a: number, b: number, n = 20000) => range(n).reduce((s, i) => s + ((x) => inner(x, x < a ? b : 0))((i + 0.5) / n) / n, 0);
  for (const [a, b] of [[0.5, 0.5], [0.2, 0.6], [1, 0.3], [0.05, 0.04], [0.5, 1]]) near(sum(a, b), without(a, b), 1e-3);
  near(without(0.1, 0.3), without(0.2, 0.6));
});

test("coins: the ratio is a density, and its mean for the fair coin is 1", () => {
  const choose = (n: number, k: number): number => (k ? (choose(n - 1, k - 1) * n) / k : 1);
  for (const p of [0.05, 0.5, 0.6]) near(range(11).reduce((s, k) => s + (choose(10, k) / 1024) * Math.exp(logRatio(p, k, 10 - k)), 0), 1);
  near(Math.exp(logRatio(0.6, 7, 3)), 1.2 ** 7 * 0.8 ** 3);
  near(chance(logRatio(0.6, 7, 3)), 0.6473, 1e-3);
});

test("late points: the intervals agree with the definition", () => {
  for (const kind of ["powers", "tower", "round", "away"] as Kind[])
    for (const N of [1, 2, 5, 20])
      for (const x of [0.001, 0.02, 0.13, 0.37, 0.5, 0.77, 0.93, 0.97, 0.9999, ...(kind === "away" ? [1.5, 4.5, 5.5, 19.5, 33.5] : [])]) {
        const bad = range(3000).some((i) => value(kind, N + i, x) > ACCURACY);
        const [l, r] = late(kind, N);
        assert.equal(bad, x > l && x < r, `${kind} ${N} ${x}`);
      }
});

test("strips: the common part agrees with the definition, and a crowded set must meet its copy", () => {
  for (let k = 0; k < 2 ** STRIPS; k += 1) {
    const set = range(STRIPS).filter((i) => (k >> i) & 1);
    for (let t = 1; t <= 24; t++) {
      const both = common(set, t);
      const length = both.reduce((s, [a, b]) => s + b - a, 0);
      assert.equal(length, range(24).filter((h) => set.includes(h >> 1) && h >= t && set.includes((h - t) >> 1)).length);
      if (crowded(set, t)) assert.ok(length > 0);
    }
  }
});

test("a linear map multiplies the area of the cat by the determinant", () => {
  for (const m of [{ a: 1, b: 1, c: 0, d: 1 }, { a: 0.3, b: -1.2, c: 1.1, d: 0.4 }, { a: 1, b: 2, c: 0.5, d: 1 }]) near(area(CAT.map((v) => send(m, v))), Math.abs(m.a * m.d - m.b * m.c) * area(CAT));
});

test("dust: its length, its gaps, and what a window sees", () => {
  for (const d of DUSTS) {
    const all = gaps(d, 0, 1, 1e-6);
    near(1 - all.reduce((s, [a, b]) => s + b - a, 0), d.length, 0.02);
    for (const x of [0.1, 0.37, 0.61, 0.95]) near(before(d, x), x - all.reduce((s, [a, b]) => s + Math.max(0, Math.min(b, x) - a), 0), 0.02);
    for (const x of [0.01, 0.3, 0.52, 0.99]) {
      const g = grain(d, x);
      assert.ok(gaps(d, 0, 1, 1e-9).every(([a, b]) => g <= a || g >= b));
      near(part(d, g, 2 ** -14), d.length ? 1 : 0, 0.05);
    }
    near(part(d, edge(d), 2 ** -14), d.length ? 0.5 : 0, 0.05);
    near(part(d, 0, 2 ** -14), d.length ? 0.5 : 0, 0.05);
  }
});

test("the sun: the shade agrees with the definition, and no valley ends lower than it begins", () => {
  for (let k = 0; k < 4000; k++) {
    const h = range(7).map((i) => mod(Math.floor(k * (i + 3) * 7.13 + i * i * k * 0.37), 5));
    const s = shade(h);
    for (let x = 0.05; x < 6; x += 0.1) {
      const dark = [...range(7).filter((i) => i > x), x].some((y) => at(h, y) > at(h, x) + 1e-9);
      assert.equal(s.some(([a, b]) => x > a + 1e-9 && x < b - 1e-9), dark, `${h} at ${x}`);
    }
    for (const i of [1, 2, 3, 4, 5]) assert.equal(s.some(([a, b]) => i > a && i < b), h.slice(i + 1).some((y) => y > h[i]), `${h} at ${i}`);
    for (const [a, b] of s) assert.ok(at(h, a) <= at(h, b) + 1e-9);
    const { up, down } = ways(h);
    assert.equal(up - down, h[6] - h[0]);
  }
});

test("seed: the density belongs to the part within a distance", () => {
  for (const c of [0.25, 0.5, 1, 2]) {
    for (const r of [0.3, 0.8]) near((within(r + 1e-5, c) - within(r - 1e-5, c)) / 2e-5 / (2 * r), dense(r, c), 1e-4);
    near(GRAINS.filter(([s]) => s ** c <= 0.5).length / GRAINS.length, within(0.5, c), 0.05);
  }
  near(dense(0.2, 0.5), 1);
});

test("the own block: the rules agree with the blocks themselves", () => {
  for (const high of [-1, 0, 0.5, 1, 2])
    for (const long of [-2, -1, 0, 1])
      for (const place of ["stays", "round", "away"] as Place[]) {
        const b: Block = { high, long, place };
        const [n, l] = [4000, where(b, 4000)[1]];
        const s = senses(b);
        assert.equal(n ** high * l < 0.05, s.mean);
        assert.equal(blockArea(b) < 0, s.mean);
        assert.equal(n ** high < 0.1 || l < 0.05, s.measure);
        // Late in the sequence: is a point hit again by a block that is not small?
        let [from, hit] = [0, 0];
        for (let k = 1; k < 60000; k++) {
          const w = Math.min(k ** long, place === "round" ? 1 : Infinity);
          const start = place === "round" ? from : place === "away" ? k : 0;
          if (k > 100 && k ** high > 0.1 && (place === "round" ? mod(0.777 - start, 1) < w : 0.777 >= start && 0.777 < start + w)) hit++;
          from = (from + w) % 1;
        }
        assert.equal(hit === 0, s.points, JSON.stringify(b));
        if (place === "round" && s.measure) assert.equal(s.mean, smallCaps(b)); // Vitali, on a space of size 1
      }
});

test("copies: the number s, and the pieces lie in the stick", () => {
  near(exponent([1 / 3, 1 / 3]), Math.log(2) / Math.log(3));
  near(2 ** exponent([1 / 2, 1 / 4]), (1 + Math.sqrt(5)) / 2);
  for (const r of [[0.05, 0.6], [0.6, 0.6], [0.45, 0.05, 0.45], [0.05, 0.45, 0.45], [0.15, 0.45, 0.45]]) {
    for (const [a, l] of pieces(r, 3)) assert.ok(a > -1e-9 && a + l < 1 + 1e-9);
    near(starts(r).at(-1)! + r.at(-1)!, 1);
  }
});

test("shadows: without a gap exactly between tan = 1/3 and tan = 3", () => {
  for (let deg = 0; deg <= 90; deg++) {
    const t = Math.tan((deg * Math.PI) / 180);
    for (const n of [1, 2, 3, 4, 5]) {
      const s = shadow(n, deg);
      assert.equal(s.length === 1, t >= 1 / 3 && t <= 3);
      if (deg % 90) assert.equal(s.length, 2 ** Math.min(n, cutsAt(deg))); // and more steps than cuts change nothing
      if (deg % 90 === 0) assert.deepEqual([s.length, s.reduce((a, [l, r]) => a + r - l, 0).toFixed(6)], [2 ** n, ((2 / 3) ** n).toFixed(6)]);
    }
  }
  assert.equal(corners(3).length, 64);
});
