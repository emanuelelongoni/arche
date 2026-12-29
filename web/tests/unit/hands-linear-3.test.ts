/** The mathematics behind the drawings on perturbation, several operators and inequalities, on all small cases. */
import assert from "node:assert/strict";
import test from "node:test";
import { bound, fair, plan, value, type P } from "../../components/study/hands/lin-inequalities/bakery.ts";
import { add, clip, decide, inside, proves, type Row } from "../../components/study/hands/lin-inequalities/rows.ts";
import { against, least, most as worst, num, pays, solve, type Game } from "../../components/study/hands/lin-inequalities/strategies.ts";
import { either, type P as Point } from "../../components/study/hands/lin-inequalities/wall.ts";
import { circle, cut, eigen, value as at, without, type Mat, type V3 } from "../../components/study/hands/lin-perturb/forms.ts";
import { matrix, tooMuch, transfers } from "../../components/study/hands/lin-perturb/horn.ts";
import { border, point, shadow, size, vector, type C, type Tri } from "../../components/study/hands/lin-perturb/range.ts";
import { eigenvalues, parts as groups, radii } from "../../components/study/hands/lin-perturb/roots.ts";
import { SIGNS, factor, image, parts } from "../../components/study/hands/lin-several/signs.ts";
import { block, dimension, most, quarrel, quarrels, type Place } from "../../components/study/hands/lin-several/units.ts";

const close = (a: number, b: number, e = 1e-7) => assert.ok(Math.abs(a - b) < e, `${a} is not ${b}`);
const range = (lo: number, hi: number) => Array.from({ length: hi - lo + 1 }, (_, i) => lo + i);
/** All lists of n whole numbers from lo to hi. */
const lists = (n: number, lo: number, hi: number): number[][] => (n ? lists(n - 1, lo, hi).flatMap((l) => range(lo, hi).map((v) => [...l, v])) : [[]]);

const symmetric = lists(6, -1, 1).map(([a, b, c, d, e, f]): Mat => [[a, b, c], [b, d, e], [c, e, f]]);

test("eigenvalues are decreasing, belong to their vectors, and those of a part lie between them", () => {
  for (const a of symmetric) {
    const { values, vectors } = eigen(a);
    vectors.forEach((v, k) => {
      close(Math.hypot(...v), 1);
      a.forEach((r, i) => close(r.reduce((s, x, j) => s + x * v[j], 0), values[k] * v[i]));
      close(at(a, v), values[k]);
    });
    assert.ok(values[0] >= values[1] && values[1] >= values[2]);
    for (const off of [0, 1, 2]) {
      const mu = eigen(without(a, off)).values;
      [0, 1].forEach((k) => assert.ok(values[k] >= mu[k] - 1e-9 && mu[k] >= values[k + 1] - 1e-9));
    }
  }
});

test("the middle axis stands between the two half-axes of every cut, and one cut is a circle", () => {
  for (const axes of lists(3, 1, 4) as V3[]) {
    const [c, b, a] = [...axes].sort((p, q) => p - q);
    for (const n of lists(3, -2, 2).filter((v) => v.some(Boolean))) {
      const l = Math.hypot(...n);
      const { long, short } = cut(axes, n.map((x) => x / l) as V3);
      assert.ok(a + 1e-9 >= long && long >= b - 1e-9 && b + 1e-9 >= short && short >= c - 1e-9);
    }
    const round = cut(axes, circle(axes));
    close(round.long, b, 1e-6);
    close(round.short, b, 1e-6);
  }
});

test("a diagonal is possible exactly if no sum of its largest entries is too large", () => {
  for (const l of lists(3, -1, 4).filter(([a, b, c]) => a >= b && b >= c))
    for (const [p, q] of lists(2, -2, 5)) {
      const d = [p, q, l[0] + l[1] + l[2] - p - q];
      const m = matrix(l, d);
      const possible = Math.max(...d) <= l[0] && Math.min(...d) >= l[2];
      assert.equal(!!m, possible, `${l} ${d}`);
      assert.equal(tooMuch(d, l) === 0, possible);
      if (!m) continue;
      d.forEach((x, i) => close(m[i][i], x));
      eigen(m).values.forEach((x, i) => close(x, l[i]));
      const sorted = [...d].sort((x, y) => y - x);
      const steps = transfers(l, sorted);
      assert.ok(steps.length <= 2);
      assert.deepEqual(steps.length ? steps[steps.length - 1].list : l, sorted);
    }
});

test("every eigenvalue lies in a disc of the rows and of the columns, in all units", () => {
  const all: Mat[] = [
    ...lists(6, -1, 1).map(([a, b, c, d, e, f]): Mat => [[2, a, b], [c, 0, d], [e, f, -1]]),
    ...range(-10, 10).map((p): Mat => [[p, 0, 0], [0, p, 0], [0, 0, p]]),
    ...range(-10, 10).map((p): Mat => [[p, 1, 0], [0, p, 0], [0, 0, p]]),
  ];
  for (const a of all) {
    const l = eigenvalues(a);
    close(l.reduce((s, z) => s + z.re, 0), a[0][0] + a[1][1] + a[2][2]);
    for (const s of [[1, 1, 1], [4, 1, 0.25]])
      for (const columns of [false, true]) {
        const r = radii(a, s, columns);
        for (const z of l) assert.ok(r.some((q, i) => Math.hypot(z.re - a[i][i], z.im) <= q + 1e-6), `${a} ${s}`);
      }
  }
});

test("each separate part of a symmetric matrix holds as many eigenvalues as rows", () => {
  for (const a of symmetric.map((m): Mat => m.map((r, i) => r.map((x, j) => (i === j ? [6, 0, -5][i] + x : x))))) {
    const r = radii(a, [1, 1, 1]);
    const l = eigen(a).values;
    for (const g of groups(a, r)) assert.equal(l.filter((x) => g.some((i) => Math.abs(x - a[i][i]) <= r[i] + 1e-7)).length, g.length);
  }
});

test("the four vectors of signs are eigenvectors for all numbers, and split every vector", () => {
  for (const n of lists(4, -2, 2)) {
    SIGNS.forEach((v, k) => {
      assert.notEqual(factor(n, v), null);
      close(image(n, v)[0], factor(n, SIGNS[k])!);
    });
    const p = parts(n);
    n.forEach((x, i) => assert.equal(p.reduce((s, q, k) => s + q * SIGNS[k][i], 0), 4 * x));
  }
  assert.equal(factor([2, 5, -1, 3], [1, 1, 0, 0]), null);
});

test("matrices with one 1 commute as their products say, and no choice beats the bound", () => {
  const places = (n: number) => range(0, n * n - 1).map((t): Place => [Math.floor(t / n), t % n]);
  const times = ([i, j]: Place, [k, l]: Place) => (j === k ? `${i},${l}` : "0");
  for (const p of places(4)) for (const q of places(4)) assert.equal(quarrel(p, q), times(p, q) !== times(q, p));
  for (const n of [2, 3, 4]) {
    let best = 0;
    for (let set = 0; set < 2 ** (n * n); set++) {
      const chosen = places(n).filter((_, t) => (set >> t) & 1);
      if (chosen.length + 1 > best && !quarrels(chosen).length) best = Math.max(best, dimension(chosen, n));
    }
    assert.equal(best, most(n));
  }
  for (const n of range(2, 12)) assert.equal(Math.max(...range(1, n - 1).map((k) => dimension(block(n, k), n))), most(n));
});

test("a system of inequalities has a solution or weights against it", () => {
  const rows = lists(3, -1, 1).map(([p, q, b]): Row => ({ a: [p, q], b }));
  for (const r of rows) for (const s of rows) for (const t of rows) {
    const three = [r, s, t];
    const d = decide(three);
    if (d.y) assert.ok(proves(three, d.y));
    else assert.ok(inside(three, d.x.map((q) => q.n / q.d)));
  }
  const first: Row[] = [{ a: [1, 2], b: 4 }, { a: [-1, 1], b: -3 }, { a: [0, -1], b: -1 }];
  assert.deepEqual(decide(first).y, [1, 1, 3]);
  assert.deepEqual(add(first, [1, 1, 3]), { a: [0, 0], b: -2 });
  assert.equal(proves(first, [1, 1, 1]), false);
});

test("the drawn part of a half plane satisfies its inequality", () => {
  const box: [number, number][] = [[-3, -3], [3, -3], [3, 3], [-3, 3]];
  for (const [p, q, b] of lists(3, -2, 2)) for (const x of clip(box, { a: [p, q], b })) assert.ok(p * x[0] + q * x[1] <= b + 1e-9);
});

test("a vector lies in the cone or behind a wall", () => {
  const all = lists(2, -2, 2) as Point[];
  for (const a of all) for (const c of all) for (const b of all) {
    const r = either(a, c, b);
    if (r.f) {
      assert.ok(r.f.every((q) => q.n >= 0 && q.d > 0));
      [0, 1].forEach((i) => close((r.f[0].n / r.f[0].d) * a[i] + (r.f[1].n / r.f[1].d) * c[i], b[i]));
    } else {
      const dot = (v: Point) => r.y[0] * v[0] + r.y[1] * v[1];
      assert.ok(dot(a) >= 0 && dot(c) >= 0 && dot(b) < 0);
    }
  }
});

test("no plan earns more than fair prices allow, and in the bakery they meet at 14", () => {
  const half = lists(2, 0, 14).map(([p, q]): P => [p / 2, q / 2]);
  for (const b of [[4, 6], [7, 6], [2, 9]] as P[]) {
    const best = Math.max(...half.filter((x) => plan(x, b)).map(value));
    const least = Math.min(...half.filter(fair).map((y) => bound(y, b)));
    assert.ok(best <= least);
    if (b[0] === 4) assert.deepEqual([best, least], [14, 14]);
    if (b[0] === 7) assert.deepEqual([best, least], [18, 18]);
  }
});

test("in every small game both sides hold the same number, openly or by chance", () => {
  for (const [a, b, c, d] of lists(4, -3, 4)) {
    const g: Game = [[a, b], [c, d]];
    const { p, q, v, open } = solve(g);
    for (const s of [p, q]) assert.ok(num(s) >= 0 && num(s) <= 1);
    assert.deepEqual(least(against(g, p)), v);
    assert.deepEqual(worst(pays(g, q)), v);
    assert.equal(open, Math.max(Math.min(a, b), Math.min(c, d)) === Math.min(Math.max(a, c), Math.max(b, d)));
  }
});

test("the values on unit vectors are the shadow of the sphere", () => {
  const times = (x: C, y: C): C => [x[0] * y[0] - x[1] * y[1], x[0] * y[1] + x[1] * y[0]];
  const bar = ([x, y]: C): C => [x, -y];
  const angles = range(0, 7).map((k) => (k * Math.PI) / 4);
  for (const [a0, a1, d0, d1, b] of lists(5, -1, 2).filter((l) => l[4] >= 0)) {
    const m: Tri = { a: [a0, a1], d: [d0, d1], b };
    const { long, short, right } = size(m);
    const middle: C = [(a0 + d0) / 2, (a1 + d1) / 2];
    for (const t of range(0, 4).map((k) => (k * Math.PI) / 8)) {
      for (const s of angles) {
        const [v1, v2]: [C, C] = [[Math.cos(t), 0], [Math.sin(t) * Math.cos(s), Math.sin(t) * Math.sin(s)]];
        const p = point(v1, v2);
        close(Math.hypot(...p), 1);
        const parts = [times(m.a, times(bar(v1), v1)), times([b, 0], times(bar(v1), v2)), times(m.d, times(bar(v2), v2))];
        const value = shadow(m, p);
        [0, 1].forEach((i) => close(value[i], parts.reduce((sum, x) => sum + x[i], 0)));
        assert.ok(value[0] <= right + 1e-9);
        const [w1, w2] = vector(p);
        point(w1, w2).forEach((x, i) => close(x, p[i], 1e-6));
        // The sum of the distances from the eigenvalues, which are the foci.
        assert.ok(Math.hypot(value[0] - a0, value[1] - a1) + Math.hypot(value[0] - d0, value[1] - d1) <= 2 * long + 1e-9);
      }
    }
    for (const [x, y] of border(m)) {
      const r = Math.hypot(x - middle[0], y - middle[1]);
      assert.ok(r <= long + 1e-9 && r >= short - 1e-9);
      if (b) close(Math.hypot(x - a0, y - a1) + Math.hypot(x - d0, y - d1), 2 * long);
    }
  }
});
