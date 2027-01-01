import assert from "node:assert/strict";
import { test } from "node:test";
import { AVERAGE, moments, speed, way } from "../../components/study/hands/ana-deriv/car.ts";
import { ROADS, chord, ends, moment, place } from "../../components/study/hands/ana-deriv/chords.ts";
import { CURVES, part } from "../../components/study/hands/ana-deriv/lines.ts";
import { POLYS, walk as follow } from "../../components/study/hands/ana-deriv/newton.ts";
import { core, excess, factors, remainder, sides } from "../../components/study/hands/ana-deriv/senses.ts";
import { f, fall, slope } from "../../components/study/hands/ana-deriv/trembling.ts";
import { average, fastest, inLine, long, position, velocity, when, type Arrow } from "../../components/study/hands/ana-deriv/velocities.ts";
import { size, w, walk } from "../../components/study/hands/ana-deriv/zeros-win.ts";

const near = (a: number, b: number, e = 1e-9) => assert.ok(Math.abs(a - b) <= e, `${a} is not ${b}`);

test("a line with the wrong slope misses by a fixed part of the step, the slope by less and less", () => {
  for (const c of CURVES)
    for (let s = -2; s <= 2; s += 0.25)
      for (const h of [1e-7, -1e-7]) {
        if (c.slope !== null) near(part(c, s, h), Math.abs(s - c.slope), 1e-5);
        else assert.ok(Math.max(part(c, s, h), part(c, s, -h)) >= 1);
      }
});

test("a car with a speed at every moment always drives at the average speed once, however the reader drives", () => {
  for (let a = 0; a <= 10; a += 0.5)
    for (let b = a; b <= 10; b += 0.5)
      for (let c = b; c <= 10; c += 0.5) {
        const drive = [0, a, b, c, 10];
        const at = moments(drive);
        if (at === "always") {
          assert.deepEqual(drive, [0, 2.5, 5, 7.5, 10]);
          continue;
        }
        assert.ok(at.length > 0, String(drive));
        for (const t of at) near(speed(drive, t), AVERAGE, 1e-6);
        let last = 0;
        for (let t = 0; t <= 4; t += 0.125) {
          assert.ok(way(drive, t) >= last - 1e-9 && speed(drive, t) >= -1e-9);
          last = way(drive, t);
        }
        drive.forEach((km, i) => near(way(drive, i), km));
        for (const i of [1, 2, 3]) near(speed(drive, i - 1e-9), speed(drive, i), 1e-6);
      }
});

test("Newton's walk: every start on the scale, and what the page says about it", () => {
  POLYS.forEach((p, i) => {
    for (const z of p.zeros) near(p.f(z), 0, 1e-12);
    for (let k = -280; k <= 280; k++) {
      const x = k / 100;
      const { points, end } = follow(p, x);
      if (end.kind === "level") near(p.df(points.at(-1)!), 0, 1e-12);
      if (end.kind === "wanders") {
        assert.equal(i, 1);
        assert.ok(points.slice(-10).every((q) => Math.min(Math.abs(q), Math.abs(q - 1)) < 1e-6));
      }
      // The page names the place of the level tangent only where another zero may win.
      if (i === 2 && end.kind === "zero" && Math.abs(x) <= 0.44) assert.equal(end.zero, 0);
      if (i === 2 && end.kind === "zero" && Math.abs(x) >= 0.58) assert.equal(end.zero, Math.sign(x));
    }
  });
});

test("the walk from a whole number solves x² = 2 in the sense of the primes of its first numerator, and of no other", () => {
  for (let s = 1; s <= 60; s++) {
    const all = sides(s, 4);
    const M = BigInt(core(s));
    all.forEach((x, k) => k && assert.equal(excess(x), M ** (2n ** BigInt(k))));
    for (const [p, e] of factors(core(s)))
      for (let k = 0; k < 4; k++) {
        const m = BigInt(p) ** BigInt(e * 2 ** k);
        assert.notEqual(all[k][1] % BigInt(p), 0n);
        const r = remainder(all[k], m);
        assert.equal((r * r - 2n) % m, 0n);
      }
  }
  assert.deepEqual(sides(3)[3], [72097n, 50952n]);
  assert.equal(remainder(sides(3)[2], 2401n), 2166n);
});

test("each step in the plane squares w, and the nearer zero wins", () => {
  for (let i = -24; i <= 24; i++)
    for (let j = -24; j <= 24; j++) {
      const z: [number, number] = [i / 10, j / 10];
      if (j === 0 && Math.abs(i) === 10) continue;
      const points = walk(z, 60);
      if (i === 0) {
        assert.ok(points.every((p) => p[0] === 0));
        // Only the starts at 0, i and -i come to 0 on this grid.
        assert.equal(points.length < 61, [0, 10, -10].includes(j));
        for (const p of points) near(size(w(p)), 1);
      } else near(points.at(-1)![0], Math.sign(i), 1e-9);
      const [a, b] = [w(points[0]), points[1] && size(w(points[0])) < 100 ? w(points[1]) : null];
      if (b) {
        near(b[0], a[0] ** 2 - a[1] ** 2, 1e-6 * (1 + size(b) ** 2));
        near(b[1], 2 * a[0] * a[1], 1e-6 * (1 + size(b) ** 2));
      }
    }
});

test("however close to 0, there are two points between which the function falls", () => {
  for (let k = 1; k <= 8; k++) {
    const { n, from, to } = fall(1 / 2 ** k);
    assert.ok(0 < from && from < to && to < 1 / 2 ** k && f(from) > f(to));
    near(slope(1 / (2 * Math.PI * n)), -1, 1e-9);
    assert.ok(from < 1 / (2 * Math.PI * n) && 1 / (2 * Math.PI * n) < to);
    for (let i = 1; i < 50; i++) assert.ok(slope(from + ((to - from) * i) / 50) < 0);
  }
});

test("the slope of the turning chord goes without a jump from one tangent to the other, and is a slope of the road", () => {
  for (const r of ROADS) {
    near(chord(r, 0), r.slope(r.a));
    near(chord(r, 2), r.slope(r.b));
    near(chord(r, 1e-6), chord(r, 0), 1e-4);
    near(chord(r, 2 - 1e-6), chord(r, 2), 1e-4);
    for (let j = 1; j < 40; j++) {
      const [m, at] = [j / 20, place(r, j / 20)];
      const [x, y] = ends(r, m);
      assert.ok(x < at && at < y);
      near(r.slope(at), chord(r, m), 1e-3);
    }
    const [lo, hi] = [r.slope(r.a), r.slope(r.b)];
    for (let c = Math.ceil(lo * 20) / 20; c <= hi; c += 0.05) {
      near(chord(r, moment(r, c)), c, 1e-6);
      near(r.slope(place(r, moment(r, c))), c, 1e-3);
    }
  }
});

test("the average velocity: always met if the arrows end on a line, and never beyond the largest speed", () => {
  let s = 7;
  const next = () => ((s = (s * 48271) % 2147483647) % 13) / 2 - 3;
  let missed = 0;
  for (let k = 0; k < 4000; k++) {
    const line = k % 2 === 0;
    const vs = Array.from({ length: 4 }, () => (line ? [next(), 1] : [next(), next()]) as Arrow);
    const [a, t] = [average(vs), when(vs)];
    if (t === null) missed++;
    else velocity(vs, t).forEach((c, i) => near(c, a[i], 1e-8));
    if (inLine(vs)) assert.notEqual(t, null);
    if (line) assert.ok(inLine(vs));
    assert.ok(long(position(vs, 3)) <= 3 * fastest(vs) + 1e-9);
  }
  assert.ok(missed > 1000);
});
