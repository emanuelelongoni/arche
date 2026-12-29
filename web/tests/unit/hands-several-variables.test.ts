import assert from "node:assert/strict";
import test from "node:test";
import { comes, corrections, hand, off, slope, turnFor, reachable } from "../../components/study/hands/ana-contract/arm-angles.ts";
import { climb, flats, garden, height, hill, multiplier, onMap, through } from "../../components/study/hands/ana-contract/best-points.ts";
import { LANDS, meeting, roots } from "../../components/study/hands/ana-contract/lines-heights.ts";
import { extremes, parabolas, stretch, value, verdict } from "../../components/study/hands/ana-linearise/forms.ts";
import { best, country, dist, pipes, pull, wall } from "../../components/study/hands/ana-optimisation/lands.ts";
import { contour, type Vec } from "../../components/study/hands/contours.ts";
import { count, island, kind, marks, ranks, shuffled, swap, torus, triangles, wet, type Rings } from "../../components/study/hands/top-morse/landscape.ts";

const near = (x: number, y: number, e = 1e-6) => assert.ok(Math.abs(x - y) < e, `${x} ${y}`);

test("contour lines: every piece lies on the line, and a circle has its length", () => {
  const pieces = contour((x, y) => x * x + y * y, 1, { x: [-2, 2], y: [-2, 2] });
  for (const [a, b] of pieces) for (const p of [a, b]) near(Math.hypot(...p), 1, 2e-3);
  near(pieces.reduce((s, [a, b]) => s + dist(a, b), 0), 2 * Math.PI, 0.02);
});

test("the arm: the derivative, the table of the page, and the turn for one millimetre", () => {
  for (const a of [0, 0.7, 2.5, -1]) for (const b of [0, 0.3, 1.6, 3.1]) {
    const m = slope([a, b]);
    near(m[0][0] * m[1][1] - m[0][1] * m[1][0], Math.sin(b));
    for (const k of [0, 1]) {
      const h: Vec = k ? [a, b + 1e-6] : [a + 1e-6, b];
      for (const i of [0, 1]) near((hand(h)[i] - hand([a, b])[i]) / 1e-6, m[i][k], 1e-5);
    }
    const [r, s] = [Math.hypot(...hand([a, b])), turnFor(b, -0.004)];
    if (s !== null) near(Math.hypot(...hand([a, b + s])), r - 0.004);
  }
  const all = corrections([0, Math.PI / 2], [1.2, 1.1], 4);
  assert.deepEqual(all.map((x) => (250 * off(x, [1.2, 1.1])).toFixed(1)), ["55.9", "5.3", "0.7", "0.1", "0.0"]);
  assert.equal(comes([0, Math.PI / 2], [1.2, 1.1]), "same");
  // A place beyond the reach, and a place that is reached only after many more corrections: 400 of them decide neither.
  assert.equal(comes([0, Math.PI / 2], [2, 2]), "open");
  assert.equal(comes([0, Math.PI / 2], [-0.4, 1.55]), "open");
  assert.ok(off(corrections([0, Math.PI / 2], [-0.4, 1.55], 1500).at(-1)!, [-0.4, 1.55]) < 1e-12);
  // The stretched arm folds the square of angles: both halves are outlined the same way round, and the arc of full reach belongs to both.
  const halves = reachable([0, 0], 0.1);
  assert.equal(halves.length, 2);
  const turn = (p: readonly (readonly number[])[]) => p.reduce((s, [x, y], i) => { const [u, v] = p[(i + 1) % p.length]; return s + x * v - y * u; }, 0);
  assert.ok(halves.every((h) => turn(h) > 0 && Math.max(...h.map(([x, y]) => Math.hypot(x, y))) > 2 - 1e-12));
  assert.equal(reachable([0, Math.PI / 2], 0.1).length, 1);
  assert.deepEqual(corrections([0, 0], [1, 1], 3), []);
  assert.equal(turnFor(0, 0.004), null);
  near((turnFor(0, -0.004)! * 180) / Math.PI, 7.25, 0.01);
});

test("landscapes and roots: slopes agree with small steps, roots are roots, speeds with small changes", () => {
  for (const l of LANDS) for (const x of [-1.3, 0, 0.4, 1]) for (const y of [-0.9, 0, 1, 1.7]) {
    near((l.f(x + 1e-6, y) - l.f(x - 1e-6, y)) / 2e-6, l.fx(x, y), 1e-5);
    near((l.f(x, y + 1e-6) - l.f(x, y - 1e-6)) / 2e-6, l.fy(x, y), 1e-5);
  }
  for (let p = -9; p <= 3; p++) for (let k = -120; k <= 120; k++) {
    const c = k / 10;
    const all = roots(p, c);
    const signs = contourless((t) => t ** 3 + p * t + c);
    const single = all.filter((r) => r.speed !== null);
    assert.equal(single.length, all.length === 2 || (p === 0 && c === 0) ? all.length - 1 : signs, `${p} ${c}`);
    for (const { t, speed } of all) {
      near(t ** 3 + p * t + c, 0);
      if (speed !== null && Math.abs(speed) < 5) near((roots(p, c + 1e-6).reduce((a, b) => (Math.abs(b.t - t) < Math.abs(a.t - t) ? b : a)).t - t) / 1e-6, speed, 1e-3);
    }
  }
  near(meeting(-7), 7.128, 1e-3);
  assert.deepEqual(roots(-3, 2).map((r) => [r.t, r.speed !== null]), [[-2, true], [1, false]]);
});
/** How often a function changes its sign between -5 and 5. */
const contourless = (f: (t: number) => number) => {
  let n = 0;
  for (let i = 0, was = f(-5.00013); i < 40000; i++) {
    const now = f(-5.00013 + (i + 1) * 0.00025);
    if (now * was < 0) n++;
    was = now;
  }
  return n;
};

test("the path on the hill and the garden: no place is better than the one that is named", () => {
  // The walker stays where it is if the new path is on the map there, and else goes to a place that the map shows.
  assert.equal(onMap([1.6, -1.4, 1.6], -1.165), -1.165);
  assert.ok(Math.abs(through([1.6, -1.4, 1.6]).y(onMap([1.6, -1.4, 1.6], 2.9))) <= 1.95);
  for (const l of [-1.6, 0, 1, 1.6]) for (const m of [-1.4, 0, 0.8]) for (const r of [-1, 0, 1.6]) {
    const q = through([l, m, r]);
    near(q.y(-2.5), l), near(q.y(0), m), near(q.y(2.5), r);
    const all = flats(q);
    const top = all.find((f) => f.kind === "highest" || f.kind === "one of two")!;
    for (let x = -8; x <= 8; x += 0.05) assert.ok(height(q, x) <= height(q, top.x) + 1e-6);
    for (const { x } of all) {
      near(climb(q, x), 0);
      const y = q.y(x); // Df = λ Dg, with g = y - q(x)
      near((hill(x + 1e-6, y) - hill(x - 1e-6, y)) / 2e-6, multiplier(q, x) * -q.slope(x), 1e-5);
    }
  }
  assert.deepEqual(flats(through([1.6, -1.4, 1.6])).map((f) => f.kind), ["one of two", "lowest", "one of two"]);
  for (const u of [0, 1.5, 2, 3, 4]) for (const v of [0.4, 2, 3.7]) for (const t of [0, 0.4, 1]) {
    const g = garden([u, v], t);
    for (let x = -1; x <= 2 + t + 1e-9; x += 0.1) for (let y = -1; y <= 2 + 1e-9; y += 0.1) assert.ok((x - u) ** 2 + (y - v) ** 2 >= g.least - 1e-9);
    assert.ok(garden([u, v]).least - g.least <= garden([u, v]).prices[0] * t + 1e-9);
  }
});

test("two parabolas and forms: the stretch, the verdict, and the least value on the circle", () => {
  for (const deg of [1, 10, 45, 80, 130, 179]) {
    const [u, r] = [[Math.cos((deg * Math.PI) / 180), Math.sin((deg * Math.PI) / 180)], stretch(deg)];
    for (const k of [0.01, 0.5, 0.99]) assert.ok(parabolas(k * r * u[0], k * r * u[1]) > 0);
    near(parabolas(r * u[0], r * u[1]), 0), assert.ok(parabolas(1.01 * r * u[0], 1.01 * r * u[1]) < 0);
  }
  for (let A = -4; A <= 4; A++) for (let B = -4; B <= 4; B++) for (let C = -4; C <= 4; C++) {
    const on = Array.from({ length: 720 }, (_, i): Vec => [Math.cos((i * Math.PI) / 360), Math.sin((i * Math.PI) / 360)]).map((u) => value({ A, B, C }, u));
    const [lo, hi] = extremes({ A, B, C });
    near(lo.value, Math.min(...on), 1e-3), near(hi.value, Math.max(...on), 1e-3);
    near(value({ A, B, C }, lo.at), lo.value), near(value({ A, B, C }, hi.at), hi.value);
    const want = lo.value > 1e-9 ? "pit" : hi.value < -1e-9 ? "peak" : lo.value < -1e-9 && hi.value > 1e-9 ? "pass" : "silent";
    assert.equal(verdict({ A, B, C }), want);
  }
});

test("the wall in the country, and the well: nothing on a net is better", () => {
  for (const y of [1, 2, 7, 30]) {
    const w = wall(y);
    for (let x = 1; x < 6; x += 0.001) assert.ok(country(x, y) <= w.height + 1e-9);
  }
  const places: Vec[] = [[0, 0], [3, 0], [1, 2], [6, 0.4], [3, 0.5]];
  for (const p of places) for (const q of places) for (const r of places) {
    const all = [p, q, r];
    const { at, village } = best(all);
    for (let x = -1; x <= 7; x += 0.1) for (let y = -1; y <= 3; y += 0.1) assert.ok(pipes(all, [x, y]) >= pipes(all, at) - 1e-9);
    if (village < 0) near(Math.hypot(...pull(all, at)), 0, 1e-5);
  }
});

test("surfaces: each edge in two triangles, and pits minus passes plus peaks for many heights", () => {
  const sound = (rings: Rings) => {
    rings.forEach((ring, v) => {
      assert.ok(ring.length >= 3 && new Set(ring).size === ring.length && !ring.includes(v));
      // The neighbours on both sides of an edge are the same, seen from its two ends, and in the other order.
      ring.forEach((w, i) => {
        const other = rings[w];
        const j = other.indexOf(v);
        assert.ok(j >= 0);
        const n = other.length;
        assert.equal(other[(j + n - 1) % n], ring[(i + 1) % ring.length], `${v} ${w}`);
      });
    });
    const edges = rings.reduce((s, r) => s + r.length, 0) / 2;
    return rings.length - edges + triangles(rings).length;
  };
  const isle = island();
  assert.equal(isle.places.length, 19);
  assert.equal(isle.rings[isle.sea].length, 12);
  for (const [rings, chi] of [[isle.rings, 2], [torus(4, 4), 0], [torus(3, 5), 0]] as [Rings, number][]) {
    assert.equal(sound(rings), chi);
    for (let seed = 1; seed < 200; seed++) {
      let h = shuffled(rings.length, seed);
      for (const v of [0, 3, 5]) h = swap(h, v, seed % 2 ? 1 : -1);
      assert.deepEqual([...h].sort((a, b) => a - b), rings.map((_, i) => i));
      const { pits, passes, peaks } = count(rings, h);
      assert.equal(pits - passes + peaks, chi);
      assert.equal(wet(rings, h, rings.length), chi);
      const k = seed % rings.length;
      const inside = (s: number[]) => s.every((v) => h[v] < k);
      const e = rings.flatMap((r, v) => r.filter((w) => v < w).map((w) => [v, w]));
      assert.equal(wet(rings, h, k), rings.filter((_, v) => h[v] < k).length - e.filter(inside).length + triangles(rings).filter(inside).length);
    }
  }
  assert.deepEqual(marks([true, true, false, true]), { members: 3, pairs: 2, stretches: 1 });
  assert.deepEqual([kind([true, false, true, false, true, false]).passes, kind([true, true, true]).kind, kind([false, false, false]).kind], [2, "peak", "pit"]);
  assert.deepEqual(ranks([5, 1, 3]), [2, 0, 1]);
});
