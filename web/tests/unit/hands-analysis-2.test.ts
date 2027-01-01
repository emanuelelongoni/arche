import assert from "node:assert/strict";
import test from "node:test";
import { CORNERS, GROUNDS, HOLE, RULES, amiss, factor, farNorth, inside, inverted, road, squared, surcharges, wall } from "../../components/study/hands/ana-linearise/sums.ts";
import { CURVES, LISTS, added, inTurn, pieces, together, turns } from "../../components/study/hands/ana-operators/lengths.ts";
import { LARGEST, ONE, STRAIGHT, SUM, add, apply, best, det, edge, exp, inverse, mul, nearest, norm, size, times, trace, type Four, type Pair } from "../../components/study/hands/ana-plane/two.ts";
import { FNS, at, long, seen, twoParts } from "../../components/study/hands/ana-complex/steps.ts";
import { speedAt, steady, sums, way } from "../../components/study/hands/ana-integral/speed.ts";
import { PROFILES, areaOf, edgeOf, onCircle, peakArea, peaks, sumOf } from "../../components/study/hands/ana-integral/areas.ts";
import { X, Y, areas, block, drawn, limit, over, pieces as roofPieces, roof, roofed } from "../../components/study/hands/ana-measure/blocks.ts";
import { GROWING, layers, mixed, sorted, total, under } from "../../components/study/hands/ana-measure/coins.ts";
import { MACHINE, border, doorAt, future, kept as keptBy, kinds, longest, nearly, pushed, ruler, shutAfter, slowest } from "../../components/study/hands/ana-ode/laws.ts";
import { law, looks } from "../../components/study/hands/ana-ode/logs.ts";
import { loss, missing, stacked, type End } from "../../components/study/hands/phys-observers/collisions.ts";
import { FALLS, G, MOTIONS, ROUNDS, fromLift, joined } from "../../components/study/hands/phys-observers/falls.ts";
import { OTHER, digits, dimension, inUnits, product } from "../../components/study/hands/phys-observers/units.ts";

const near = (x: number, y: number, e = 1e-8, what = "") => assert.ok(Math.abs(x - y) <= e, `${x} and ${y} ${what}`);
const all = (x: number[], y: number[], e = 1e-8) => x.forEach((v, i) => near(v, y[i], e, `${x} | ${y}`));
const FEW = [-2, -0.5, 0, 1, 1.5];
const MAPS: Four[] = FEW.flatMap((a) => FEW.flatMap((b) => FEW.flatMap((c) => FEW.map((d): Four => [a, b, c, d]))));
const area = (f: (x: number) => number, a: number, b: number, n = 20000) => Array.from({ length: n }, (_, i) => f(a + ((i + 0.5) * (b - a)) / n)).reduce((s, v) => s + v, 0) * ((b - a) / n);

test("e to the power of a map: the formula agrees with the series, and its area with the trace", () => {
  for (const A of MAPS) {
    let [sum, term] = [ONE, ONE];
    for (let k = 1; k < 60; k++) sum = add(sum, (term = times(1 / k, mul(term, A))));
    all(exp(A), sum, 1e-7);
    near(det(exp(A)), Math.exp(trace(A)), 1e-7);
    const way = pieces(A, 1, [1, 0.5]);
    all(way.at(-1)!, apply(exp(A), [1, 0.5]), 1e-3);
  }
});

test("norms of maps and of measurements, and the best measurement, against a walk round the ball", () => {
  for (const l of [LARGEST, SUM, STRAIGHT]) {
    const ball: Pair[] = Array.from({ length: 720 }, (_, i) => [Math.cos((i * Math.PI) / 360), Math.sin((i * Math.PI) / 360)] as Pair).map((v) => [v[0] / l.of(v), v[1] / l.of(v)]);
    for (const v of edge(l)) near(l.of(v), 1);
    for (const A of MAPS) near(norm(A, l), Math.max(...ball.map((v) => l.of(apply(A, v)))), 1e-3);
    for (const x of FEW) for (const y of FEW) {
      near(l.dual([x, y]), Math.max(...ball.map((v) => v[0] * x + v[1] * y)), 1e-3);
      if (!x && !y) continue;
      for (const f of best([x, y], l)) {
        near(l.dual(f), 1);
        near(f[0] * x + f[1] * y, l.of([x, y]));
      }
      // The ends are ends: no honest measurement that shows the full length lies beyond them.
      const other: Pair = x !== 0 ? [0, 1] : [1, 0];
      const c = best([x, y], l).map((f) => f[0] * other[0] + f[1] * other[1]).sort((p, q) => p - q);
      for (const [end, s] of [[c[0], -0.01], [c[1], 0.01]]) {
        const v = end + s;
        const f: Pair = x !== 0 ? [(l.of([x, y]) - v * y) / x, v] : [v, l.of([x, y]) / y];
        assert.ok(l.dual(f) > 1 + 1e-9);
      }
    }
  }
});

test("the shortest walk from a tram line, against many stops", () => {
  for (const l of [LARGEST, SUM, STRAIGHT])
    for (const u of [[2, 1], [1, 1], [2, 0]] as Pair[])
      for (let a = -1.5; a <= 5; a += 0.5) for (let b = -1.5; b <= 4; b += 0.5) {
        const got = nearest([a, b], u, l);
        const cost = (t: number) => l.of([a - t * u[0], b - t * u[1]]);
        const least = Math.min(...Array.from({ length: 2001 }, (_, i) => cost(-5 + i / 200)));
        assert.ok(got.length <= least + 1e-9 && got.length > least - 0.02);
        near(cost(got.from), got.length);
        near(cost(got.to), got.length);
        assert.ok(cost(got.from - 0.01) > got.length + 1e-9 && cost(got.to + 0.01) > got.length + 1e-9);
      }
  near(nearest([1, 3], [2, 1], STRAIGHT).length, Math.sqrt(5));
  near(nearest([1, 3], [2, 1], SUM).length, 5 / 2);
  near(nearest([1, 3], [2, 1], LARGEST).length, 5 / 3);
});

test("a step from a matrix: squares and inverses", () => {
  const S: Four = [1, 0, 0, -1];
  assert.equal(size(squared(S, [0, 0.01, 0.01, 0]).step), 0);
  assert.equal(factor(squared([2, 0, 0, 2], [3, 1, -2, 1]).step, [3, 1, -2, 1]), 4);
  assert.equal(factor(squared(S, [1, 1, 0, 0]).step, [1, 1, 0, 0]), null);
  for (const A of MAPS) {
    const H: Four = [0.01, -0.02, 0.03, 0.01];
    const s = squared(A, H);
    all(add(add(s.old, s.step), s.rest), s.all);
    const v = inverted(A, H);
    if (!v) continue;
    const [I, J] = [inverse(A)!, inverse(add(A, H))!];
    // The identity of the text: the error is (A⁻¹ − (A + H)⁻¹) H A⁻¹.
    near(v.error, size(mul(mul(add(I, times(-1, J)), H), I)), 1e-6 * (1 + size(J) ** 2));
  }
});

test("the wall, the fog, the four corners", () => {
  for (let a = 1; a < 180; a++) {
    const w = wall(a);
    if (a === 90) assert.equal(w, null);
    else {
      near(w!.at[1], w!.at[0] ** 2);
      near(w!.far, Math.hypot(...w!.at));
      near(Math.sin((a * Math.PI) / 180) * w!.at[0] - Math.cos((a * Math.PI) / 180) * w!.at[1], 0, 1e-6);
    }
  }
  for (let r = 0.05; r <= 0.7; r += 0.01) assert.ok(wall(inside(r))!.far < r);
  for (const g of GROUNDS) {
    const t = 1e-6;
    near((g.height(t, 0) - g.height(0, 0)) / t, g.slopes[0], 1e-5);
    near((g.height(0, t) - g.height(0, 0)) / t, g.slopes[1], 1e-5);
    for (const [x, y] of [[0.3, 0.2], [-0.7, 0.4], [0.5, -0.9]]) near((g.height(x, y + t) - g.height(x, y - t)) / (2 * t), g.north(x, y), 1e-6);
  }
  const [tent, crease, saddle, trembling] = GROUNDS;
  const at: Pair = [0.6, 0.4];
  const closer: Pair = [0.06, 0.04];
  near(amiss(tent, closer), 10 * amiss(tent, at));
  near(amiss(crease, closer), amiss(crease, at));
  near(amiss(saddle, closer), amiss(saddle, at) / 10);
  for (let x = -1; x <= 1; x += 0.05) assert.ok(Math.abs(amiss(trembling, [x, 0.3])) <= Math.abs(x));
  near(farNorth(tent, [0.1, 0.01]), 10, 1e-6);
  for (const t of [[2, 5, 3, 9], [1, 1, 7, 0], [4, 4, 4, 4]] as [number, number, number, number][]) {
    const s = surcharges(t);
    assert.equal(s.adult[1] - s.adult[0], s.both);
    assert.equal(s.long[1] - s.long[0], s.both);
  }
  const f = [(x: number, y: number) => (x || y ? (x * y * (x * x - y * y)) / (x * x + y * y) : 0), (x: number, y: number) => x * y + x * x * y];
  for (const h of [1, 0.1, 0.01]) for (const k of [1, 0.1, 0.01]) CORNERS.forEach((c, i) => near(c.of(h, k), (f[i](h, k) - f[i](h, 0) - f[i](0, k) + f[i](0, 0)) / (h * k)));
});

test("roads: what a rule gains is the sum of its small steps", () => {
  const slope = [([x, y]: Pair): Pair => [-y, x], ([x, y]: Pair): Pair => [y, x], ([x, y]: Pair): Pair => [-y / (x * x + y * y), x / (x * x + y * y)]];
  [...RULES, HOLE].forEach((rule, i) => {
    for (const [p, q] of [[[1, 0], [0.5, 1]], [[0.5, 1], [-1, 0]], [[1, 1], [-0.5, 1.5]]] as Pair[][]) {
      const d: Pair = [q[0] - p[0], q[1] - p[1]];
      near(rule.gain(p, q)!, area((t) => { const g = slope[i]([p[0] + t * d[0], p[1] + t * d[1]]); return g[0] * d[0] + g[1] * d[1]; }, 0, 1), 1e-6);
    }
  });
  for (let x = -1.5; x <= 1.5; x += 0.25) for (let y = -1.25; y <= 1.25; y += 0.25) {
    near(road(RULES[1], [[0, 0], [x, y], [1, 1]]).all!, 1);
    near(road(RULES[0], [[0, 0], [x, y], [1, 1]]).all!, x - y);
    const round = road(HOLE, [[1, 0], [x, y], [-1, 0]]).all;
    if (y === 0) assert.equal(round, null);
    else near(round!, Math.sign(y) * Math.PI);
  }
});

test("three instruments, lists and what is left of them, laws in turn", () => {
  for (const c of CURVES) {
    near(c.f(1), c.shows[0]);
    near(area(c.f, 0, 1), c.shows[1], 1e-6);
    near((c.f(1) - c.f(1 - 1e-6)) / 1e-6, c.shows[2], 1e-4);
  }
  for (const n of [2, 5, 20]) {
    const { shows, lengths } = added(-3, n);
    all([...shows], [-3 / n, area((x) => (-3 * x ** n) / n, 0, 1), -3], 1e-6);
    all([...lengths], [3 / n, area((x) => (3 * x ** n) / n, 0, 1)], 1e-6);
  }
  for (const l of LISTS)
    for (let N = 0; N <= 40; N++) {
      const late = Array.from({ length: 30000 }, (_, i) => Math.abs(l.at(N + 1 + i)));
      const most = late.reduce((a, b) => Math.max(a, b));
      assert.ok(most <= l.after(N) + 1e-12 && most > l.after(N) - 2e-4, `${l.name} ${N}`);
      assert.ok(l.after(N) >= l.left);
    }
  const [A, B]: Four[] = [[0, 1, 0, 0], [0, 0, 1, 0]];
  all(inTurn(A, B, 1), [2, 1, 1, 1]);
  let before = Infinity;
  for (const n of [1, 2, 4, 8, 16, 32]) {
    const gap = size(add(inTurn(A, B, n), times(-1, together(A, B))));
    assert.ok(gap < before / 1.7);
    before = gap;
    all(turns(A, B, n, [1, 0.5], 3).at(-1)!.at(-1)!, apply(inTurn(A, B, n), [1, 0.5]));
  }
  all(inTurn([0, -1.5, 1.5, 0], [0.5, 0, 0, 0.5], 3), together([0, -1.5, 1.5, 0], [0.5, 0, 0, 0.5]));
});

test("complex steps: the two parts of a function are its derivative, and the ellipse has the half axes |a| ± |b|", () => {
  for (const f of FNS)
    for (const z of [[0, 0], [1, 0.5], [-0.75, 1.25], [0, -1]] as Pair[])
      for (const h of [[1, 0], [0, 1], [1, 1]] as Pair[]) {
        const ab = f.parts(z);
        if (ab) all([...seen(f, z, h, 1e-6)], [...twoParts(ab[0], ab[1], h)], 1e-4);
      }
  assert.deepEqual(FNS.map((f) => f.parts([0, 0]) === null), [false, false, false, true]);
  all([...seen(FNS[3], [0, 0], [1, 1], 0.01)], [-1, -1]);
  for (const [a, b] of [[[1.5, 0], [0.5, 0]], [[0, 2], [1, -1]], [[1, 1], [0, 0]]] as [Pair, Pair][]) {
    const sizes = Array.from({ length: 3600 }, (_, i) => long(twoParts(a, b, at(i / 10))));
    near(Math.max(...sizes), long(a) + long(b), 1e-5);
    near(Math.min(...sizes), Math.abs(long(a) - long(b)), 1e-5);
  }
});

test("a speed: sums, the way, and the difference if it never falls", () => {
  const v = [0, 10, 20, 50, 90, 110, 120];
  for (const n of [1, 2, 3, 6, 12, 60, 360]) near(sums(v, n).upper - sums(v, n).lower, 120 / n);
  for (const w of [v, [60, 60, 20, 0, 40, 60, 60], [60, -60, 30, 0, -30, 120, 0]]) {
    const { lower, upper, boxes } = sums(w, 7);
    assert.ok(lower <= way(w, 60) && way(w, 60) <= upper);
    boxes.forEach(([lo, hi], i) => {
      const seenThere = Array.from({ length: 501 }, (_, k) => speedAt(w, (60 * (i + k / 500)) / 7));
      near(lo, Math.min(...seenThere), 0.1);
      near(hi, Math.max(...seenThere), 0.1);
    });
    for (const t of [5, 23, 60]) near(way(w, t), area((s) => speedAt(w, s) / 60, 0, t), 1e-3);
  }
  assert.ok(steady(v) && steady([3, 3, 2]) && !steady([1, 2, 1]));
});

test("stairs and hills", () => {
  for (const p of [0.5, 1, 1.3, 2, 3]) {
    for (const n of [1, 7, 100, 5000]) {
      let s = 0;
      for (let k = 1; k <= n; k++) s += k ** -p;
      near(sumOf(p, n), s, 1e-8);
      near(areaOf(p, n), area((t) => Math.exp(t) ** (1 - p), 0, Math.log(n)), 1e-3 * Math.max(1, areaOf(p, n)));
    }
  }
  for (const n of [1, 2, 3, 5]) near(peakArea(n), area(peaks, 1, n), 1e-3);
  for (const k of [1, 2, 9]) near(peaks(k), 1);
  assert.ok(peakArea(1000) < 1);
  for (const r of [0.3, 0.8, 1.1]) PROFILES.forEach((p, i) => {
    const [lo, hi] = onCircle(p, r);
    if (i === 0) near(lo, hi);
    else if (!(i === 3 && r < 1)) assert.ok(hi - lo > 1e-6);
  });
  [Math.sqrt(Math.PI), 1, 4 / 3, 2].forEach((a, i) => near(area(PROFILES[i].of, -5, 5), a, 2e-3));
  near(edgeOf(PROFILES[0], Math.exp(-1), 0.7), 1, 1e-6);
});

test("moving blocks: limits, areas and roofs are what the steps show", () => {
  for (let a = -2; a <= 2; a += 0.5)
    for (let b = -2; b <= 1; b += 0.5)
      for (const goes of [false, true]) {
        const k = { a, b, goes };
        const A = (n: number) => n ** (a + b);
        assert.equal(areas(k), A(1e6) > 1.5 ? Infinity : A(1e6) < 0.5 ? 0 : 1);
        const late = over(k, 1e6, 0.5) ? 1e6 ** a : 0;
        assert.equal(limit(k), late > 1.5 ? Infinity : late < 0.5 ? 0 : 1);
        // The roof over many steps: does its area go on growing, by as much from each power of 4 to the next?
        const roofTo = (N: number) => {
          // Cut the line at the ends of all blocks. Between two cuts the roof is level.
          const cuts = [...new Set(Array.from({ length: N }, (_, i) => block(k, i + 1)).flatMap((o) => [o.from, o.to]))].sort((x, y) => x - y);
          return cuts.slice(1).reduce((s, x, i) => s + (x - cuts[i]) * roof(k, (x + cuts[i]) / 2, N), 0);
        };
        const [r1, r2, r3] = [16, 64, 256].map(roofTo);
        const grows = (r3 - r2) / Math.max(r2 - r1, 1e-9);
        assert.equal(roofed(k), r3 - r2 < 1e-9 || grows < 0.8, `${a} ${b} ${goes} ${grows}`);
      }
});

test("the drawn roof is the lowest one over all steps", () => {
  for (const a of [-2, -1.5, -1, -0.5, 0, 0.5, 1, 1.5, 2])
    for (const b of [-2, -1.5, -1, -0.5, 0, 0.5, 1])
      for (const goes of [false, true]) {
        const [k, all] = [{ a, b, goes }, roofPieces({ a, b, goes }, 11, 7)];
        assert.equal(all[0].from, 0);
        assert.equal(all.at(-1)!.to, 11);
        all.forEach((o, i) => {
          assert.ok(o.to > o.from && (!i || o.from === all[i - 1].to));
          const h = roof(k, (o.from + o.to) / 2, 4000);
          if (o.height === Infinity) assert.ok(h > 7, `${a} ${b} ${goes}`);
          else near(h, o.height, 1e-9, `${a} ${b} ${goes}`);
        });
      }
  assert.ok(roofPieces({ a: 0, b: -2, goes: true }, 11, 7).some((o) => o.from === 8 && o.to === 8 + 1 / 64 && o.height === 1));
});

test("no block is drawn above or beside the drawn roof", () => {
  for (const a of [-2, -1.5, -1, -0.5, 0, 0.5, 1, 1.5, 2])
    for (const b of [-2, -1.5, -1, -0.5, 0, 0.5, 1])
      for (const goes of [false, true]) {
        const k = { a, b, goes };
        const top = roofPieces(k, 11, 7).map((o) => ({ from: X(o.from), to: X(o.to), y: Y(o.height) }));
        for (let n = 1; n <= 40; n++) {
          const [o, s] = [block(k, n), drawn(block(k, n))];
          near(s.x, 40 + 60 * Math.min(11, o.from), 1e-3);
          near(s.x + s.width, 40 + 60 * Math.min(11, o.to), 2e-3, `${a} ${b} ${goes} ${n}`);
          // Where a level piece of the roof and the block share more than a border, the block is not higher.
          for (const p of top) if (Math.min(p.to, s.x + s.width) - Math.max(p.from, s.x) > 1e-6) assert.ok(s.y >= p.y - 1e-6, `${a} ${b} ${goes} ${n}`);
        }
      }
  // Two blocks that are thinner than a line of the picture.
  const right = (k: Parameters<typeof block>[0], n: number) => drawn(block(k, n)).x + drawn(block(k, n)).width;
  near(right({ a: 0.5, b: -2, goes: false }, 25), 40.096, 1e-9);
  near(right({ a: 0, b: -2, goes: true }, 8), 520.938, 1e-9);
});

test("the door stays within the bound from the time that is told, and not earlier", () => {
  near(shutAfter(4, [1, 0], 0.01), 36.38448058, 1e-6);
  near(shutAfter(1, [1, 0], 0.01), 6.638352, 1e-5);
  for (let i = 1; i <= 80; i++)
    for (const start of [[1, 0], [0, 1]] as [number, number][]) {
      const [c, t] = [i / 20, shutAfter(i / 20, start, 0.01)];
      assert.ok(Math.abs(doorAt(c, start, t - 1e-4)) > 0.01, `${c} ${start}`);
      for (let s = t; s < t + 100; s += 0.05) assert.ok(Math.abs(doorAt(c, start, s)) <= 0.01 + 1e-12, `${c} ${start} ${s}`);
    }
  for (let i = 25; i <= 75; i++) if (i !== 50) for (let t = 0; t < 130; t += 0.1) assert.ok(Math.abs(pushed(i / 50, t)) <= Math.ceil((2 / Math.abs(1 - (i / 50) ** 2)) * 10) / 10);
});

test("coins in three orders, and functions that grow over cs", () => {
  for (const c of [[2, 5, 0, 2, 2, 1, 5, 3, 0, 1], Array(10).fill(3), Array(10).fill(0)]) {
    near(sorted(c).reduce((s, x) => s + x.value * x.length, 0), total(c));
    near(layers(c, 5).reduce((s, x) => s + x, 0), total(c));
    assert.deepEqual([...mixed(c)].sort(), [...c].sort());
  }
  for (const g of GROWING)
    for (const c of [0.5, 0.75, 0.95, 1])
      for (const n of [1, 2, 3, 4, 10, 40]) {
        const simple = (x: number) => g.simple.find((s) => x <= s.to)!.value;
        const from = Math.min(1, g.since(n, c));
        for (let i = 1; i <= 400; i++) {
          const x = i / 400;
          assert.ok(simple(x) <= g.limit(x) + 1e-12 && g.of(n, x) <= g.of(n + 1, x));
          if (Math.abs(x - from) > 1e-9) assert.equal(g.of(n, x) >= c * simple(x) - 1e-12, x > from, `${g.name} ${n} ${c} ${x}`);
        }
        near(g.area(n), area((x) => (x > 0 ? g.of(n, x) : g.of(n, 1e-9)), 0, 1), 0.01);
        assert.ok(under(g, c, from) <= g.area(n) + 1e-12);
      }
});

test("doors, swings and laws", () => {
  for (const c of [0.2, 1, 2.5]) {
    const y = (t: number) => doorAt(c, [1, 0.5], t);
    const d = 1e-3;
    for (const t of [0.5, 3]) near((y(t + d) - 2 * y(t) + y(t - d)) / d ** 2 + (c * (y(t + d) - y(t - d))) / d + y(t), 0, 1e-4);
    near(slowest(c), Math.min(...(c < 1 ? [c] : [c - Math.sqrt(c * c - 1), c + Math.sqrt(c * c - 1)])));
  }
  for (const w of [0.5, 0.95, 1, 1.4]) {
    const d = 1e-3;
    near(pushed(w, 0), 0);
    for (const t of [1, 20]) near((pushed(w, t + d) - 2 * pushed(w, t) + pushed(w, t - d)) / d ** 2 + pushed(w, t), Math.cos(w * t), 1e-4);
  }
  assert.deepEqual([[-2, 1, 1, -2], [0, 1, 0, 0], [2, 0, 0, 2], [0, -1, 1, 0]].map((A) => kinds(A as Four)), [{ kind: "two", l: -1, m: -3 }, { kind: "late", l: 0 }, { kind: "scalar", l: 2 }, { kind: "turn", a: 0, b: 1 }]);
  assert.ok(keptBy([-2, 1, 1, -2], [1, 1]) && !keptBy([-2, 1, 1, -2], [1, 0]));
});

test("wheels and real logarithms", () => {
  assert.deepEqual([[28, 12], [30, 12], [15, 12], [0, 5], [71, 5], [40, 3]].map(([a, k]) => Math.round(looks(a, k))), [-2, 0, 15, 0, -1, 40]);
  for (const a of [-3, -2, -1, -0.5, 0, 1, 2.5]) for (const b of [-2, 0, 1]) for (const c of [-1, 0, 3]) for (const d of [-2, -1, 1, 3]) {
    const M: Four = [a, b, c, d];
    for (const k of [-1, 0, 1]) {
      const l = law(M, k);
      const D = a * d - b * c;
      const [tr, disc] = [a + d, (a + d) ** 2 - 4 * D];
      const negative = disc >= 0 && (tr - Math.sqrt(disc)) / 2 < 0;
      const scalar = b === 0 && c === 0 && a === d;
      assert.equal("B" in l, D > 0 && (!negative || scalar), M.join(" "));
      if ("B" in l) all([...exp(l.B)], M, 1e-6);
    }
  }
});

test("a better ruler, and a law that is nearly linear", () => {
  for (const [c, g] of [[10, 1], [2, 1], [0, 3], [7, 0.5]]) {
    const V = future(c, g);
    const A = MACHINE(c, g);
    for (const z of [[1, 0], [0, 1], [2, -1]] as Pair[]) {
      near(ruler(V, z), area((t) => { const w = apply(exp(times(t, A)), z); return w[0] ** 2 + w[1] ** 2; }, 0, 60), 1e-2 * ruler(V, z));
      const [u, v] = apply(A, z);
      near(2 * V.p * z[0] * u + 2 * V.q * (z[0] * v + z[1] * u) + 2 * V.r * z[1] * v, -(z[0] ** 2 + z[1] ** 2));
    }
  }
  all(Object.values(future(10, 1)), [0.5, 2.5, 25.5]);
  // The longest moment lies between the drawn points: x = 5.5e^(−t) − 4.5e^(−3t), y = e^(−3t).
  near(longest(9, 3, [1, 1]), Math.max(...Array.from({ length: 20001 }, (_, i) => Math.hypot(5.5 * Math.exp(-i / 2e4) - 4.5 * Math.exp((-3 * i) / 2e4), Math.exp((-3 * i) / 2e4)))));
  near(longest(0, 1, [1.5, 0.5]), Math.hypot(1.5, 0.5));
  // Starts just inside the border come to rest, and starts just outside run away.
  for (const [c, g] of [[10, 1], [3, 0.5], [0, 1]]) {
    const line = border(c, g).filter(([, y]) => Math.abs(y) > 0.02 && Math.abs(y) < 0.6);
    assert.ok(line.length > 20);
    for (const [x, y] of line.filter((_, i) => i % 40 === 0)) {
      assert.equal(nearly(c, g, [x - 0.01, y]).escapes, false);
      assert.equal(nearly(c, g, [x + 0.01, y], { time: 60 }).escapes, true);
    }
  }
});

test("a collision that somebody invents: its loss for every boat, and what is missing", () => {
  for (const m of [1, 2, 3, 4]) for (const a of FEW) for (const b of FEW) {
    const end: End = { m, v: [a, b] };
    const { momentum, mass } = missing(end);
    for (const u of FEW) near(loss(end, u), loss(end, 0) - u * momentum + (u * u * mass) / 2);
  }
  near(loss({ m: 3, v: [0, 2] }, 1.7), 0);
  near(loss({ m: 3, v: [-1, 1] }, 0), 0);
  assert.equal(missing({ m: 3, v: [-1, 1] }).momentum, 4);
});

test("two balls that fall together keep momentum, and the text's numbers come out", () => {
  for (let k = 3; k <= 100; k++) for (const a of [0.5, 0.75, 1]) for (const e of [0, 0.4, 0.8, 1]) {
    const { up, low } = stacked(k, a, e);
    near(k * low + up, k * a - 1);
    near(up - low, e * (a + 1));
    assert.ok(up > 0 && up * up < 9);
    if (a === 1 && e === 1) near(k * low * low + up * up, k + 1);
  }
  near(stacked(3, 1, 1).low, 0);
  near(stacked(3, 1, 1).up ** 2, 4);
  near(stacked(600 / 58, 1, 1).up ** 2, 7, 0.01);
  near(stacked(600 / 58, 0.75, 0.8).up ** 2, 3.5, 0.01);
});

test("falls: the velocity is the slope of the way, and only the stone begins again", () => {
  for (const f of FALLS) for (const t of [0.1, 0.5, 1.5]) near(f.v(t), (f.s(t + 1e-5) - f.s(t - 1e-5)) / 2e-5, 1e-5);
  for (const t of [0, 0.4, 1.5]) for (const h of [0.2, 1]) {
    near(fromLift(FALLS[0], t, h), FALLS[0].s(h));
    near(fromLift(FALLS[1], t, h), FALLS[0].s(h));
    near(fromLift(FALLS[2], t, h), (G / 2) * (3 * t * h * h + h ** 3));
  }
  assert.ok(fromLift(FALLS[3], 0.5, 1) < 0.01);
});

test("films: which of them a slower camera changes", () => {
  const same = (i: number, x: number, k: number) => joined((n) => ROUNDS[i].whole(n, x), k).every((d, j) => Math.abs(d - joined((n) => ROUNDS[i].whole(n, x), 1)[j]) < 1e-9 * d);
  for (const k of [2, 3, 4, 5, 6]) {
    for (let x = 0; x <= 4; x += 0.5) assert.equal(same(0, x, k), x === 0 || x === 2);
    assert.deepEqual([1, 2, 3].map((i) => same(i, 1, k)), [false, true, false]);
    for (const p of [0.25, 1, 4]) for (const [i, m] of MOTIONS.entries()) {
      const spread = Math.abs(m.s(2 * k, p) / m.s(k, p) - m.s(2, p) / m.s(1, p));
      assert.ok(i ? spread > 1e-4 : spread < 1e-9, `${m.name} ${p} ${k}`);
    }
  }
  assert.deepEqual(joined((n) => ROUNDS[1].whole(n, 0), 1), [1, 2, 4, 8]);
  assert.deepEqual(joined((n) => ROUNDS[0].whole(n, 1), 2)[1], 7 / 3);
});

test("units: a product is a pure number exactly if feet and minutes do not change it", () => {
  const some = [-2, -1, 0, 1, 2];
  for (const a of some) for (const b of some) for (const c of some) for (const e of [-1, 0, 1]) for (const f of [-1, 0, 2]) {
    const p = [a, b, c, e, f];
    const pure = dimension(p).every((x) => x === 0);
    assert.equal(pure, e === 0 && a === 2 * c && b === -(c + f));
    assert.equal(pure, Math.abs(product(p, OTHER) / product(p, [1, 1, 1]) - 1) < 1e-9);
  }
  near(inUnits(9.8, [1, -2, 0], [2, Math.sqrt(2 / 9.8), 1]), 1);
  assert.deepEqual([39.478, 0.05, 0, 12000, 2, 1e-7, 3.0e8, 100].map(digits), ["39.5", "0.05", "0", "12000", "2", "1.0 · 10^−7", "3.0 · 10^8", "100"]);
});
