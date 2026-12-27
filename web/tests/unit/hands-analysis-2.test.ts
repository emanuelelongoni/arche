import assert from "node:assert/strict";
import test from "node:test";
import { CORNERS, GROUNDS, HOLE, RULES, amiss, factor, farNorth, inside, inverted, road, squared, surcharges, wall } from "../../components/study/hands/ana-linearise/sums.ts";
import { CURVES, LISTS, added, inTurn, pieces, together, turns } from "../../components/study/hands/ana-operators/lengths.ts";
import { LARGEST, ONE, STRAIGHT, SUM, add, apply, best, det, edge, exp, inverse, mul, nearest, norm, size, times, trace, type Four, type Pair } from "../../components/study/hands/ana-plane/two.ts";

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
