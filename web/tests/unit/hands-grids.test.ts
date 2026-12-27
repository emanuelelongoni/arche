import assert from "node:assert/strict";
import test from "node:test";
import * as G from "../../components/study/hands/ana-grid/schemes.ts";
import * as H from "../../components/study/hands/ana-grid/heat.ts";
import * as W from "../../components/study/hands/ana-grid/waves.ts";
import * as F from "../../components/study/hands/ana-grid/fronts.ts";
import * as L from "../../components/study/hands/ana-pieces/line.ts";
import * as T from "../../components/study/hands/ana-pieces/surface.ts";

const near = (x: number, y: number, by = 1e-9) => assert.ok(Math.abs(x - y) <= by * Math.max(1, Math.abs(y)), `${x} ${y}`);
const RULES: G.Rule[] = ["left", "right", "both", "mean", "parabola"];

test("rules for the river: right for lines, the parabola also for squares, and the factors of waves", () => {
  for (const rule of RULES) for (const r of [0.1, 0.5, 1, 1.4]) {
    const [a, b, c] = G.weights(rule, r);
    near(a + b + c, 1);
    near(a - c, r);
    if (rule === "parabola") near(a + c, r * r);
    for (const t of [0.3, 1.5, 3]) {
      const [re, im] = G.factor(rule, r, t);
      // the new value at 0 of the wave e^{ijt}
      near(re, a * Math.cos(t) + b + c * Math.cos(t));
      near(im, -a * Math.sin(t) + c * Math.sin(t));
    }
  }
});

test("the tables of the river: the first four seconds, and the largest errors with 10 to 160 steps", () => {
  const two = G.weights("left", 2);
  const one = G.step([1, 2, 1, 0, 0, 0, 0], two);
  assert.deepEqual(one.map((x) => x + 0), [1 - 2, 0, 3, 2, 0, 0, 0]);
  assert.deepEqual(G.step(one, two).map((x) => x + 0), [1, -2, -3, 4, 4, 0, 0]);
  [[10, 0.27, 0.55], [20, 0.16, 0.26], [40, 0.09, 0.21], [80, 0.05, 1.3], [160, 0.02, 1700]].forEach(([n, left, both]) => {
    near(G.travel("left", 0.5, n).wrong, left, 0.0051);
    assert.ok(Math.abs(G.travel("both", 0.5, n).wrong / both - 1) < 0.02);
  });
  assert.ok(G.travel("left", 1, 30).wrong < 1e-12);
  assert.deepEqual([G.hears("left", 1), G.hears("left", 1.1), G.hears("left", -0.1), G.hears("both", -1)], [true, false, false, true]);
});

test("heat: averages up to one half, no new extremes with the new neighbours, and the system is solved", () => {
  for (let start = 0; start < 3; start++) for (const s of [0.25, 0.5, 2, 25]) {
    const v = H.begin(start);
    const w = H.solve(v, s);
    for (let j = 1; j < H.PIECES; j++) near(w[j] - s * (w[j - 1] - 2 * w[j] + w[j + 1]), v[j]);
    for (const way of s <= 0.5 ? (["old", "new"] as const) : (["new"] as const)) for (const n of [1, 7, 40]) {
      const x = H.after(way, v, s, n);
      assert.ok(Math.min(...x) >= -1e-12 && Math.max(...x) <= 1 + 1e-12);
    }
  }
  near(H.after("old", H.begin(0), 0.5, 80)[10], 0.3034, 1e-4);
  const half = H.pass("half", H.begin(1), 4)[10];
  assert.ok(half < 0, String(half));
  assert.ok(Math.abs(H.after("old", H.begin(0), 0.6, 200)[10]) > 1e3);
});

test("waves on a grid: which wave is seen, the values are met, and the errors of the reading", () => {
  assert.deepEqual([W.slow(7, 9), W.slow(9, 9), W.slow(4, 9), W.slow(5, 9)], [-2, 0, 4, -4]);
  for (const { f } of W.SHAPES) for (const N of [5, 17]) {
    const v = W.grid(f, N);
    const g = W.shares(v);
    v.forEach((y, l) => {
      near(W.sum(g, (2 * Math.PI * l) / N), y, 1e-10);
      near(W.straight(v, (2 * Math.PI * l) / N), y, 1e-10);
    });
  }
  // The peak is 3 / (5 - 4 cos): its shares fall by one half from wave to wave.
  const g = W.shares(W.grid(W.SHAPES[1].f, 61));
  for (let j = 0; j < 10; j++) near(Math.hypot(g[j].re, g[j].im), 2 ** -j, 1e-8);
  [[9, 0.26], [17, 0.13], [33, 0.063], [65, 0.032]].forEach(([N, e]) => near(W.errors(W.SHAPES[2].f, N, 6000).waves, e, 0.0025));
});

test("a front: the weights are written into it, the table of the reading, and the rule that looks first", () => {
  for (const r of [0.2, 0.5, 0.7]) for (const q of [0, 0.3, 1]) {
    const w = F.spreadWeights(r, q * r * (1 - r));
    near(w[0] + w[1] + w[2], 1);
    near(w[0] - w[2], r);
    near(w[0] * (1 - r) ** 2 + w[1] * r * r + w[2] * (1 + r) ** 2, q * r * (1 - r));
    const v = F.front((x) => F.fixed(x, w), 1, 5);
    [w[2], w[1], w[0]].forEach((a, i) => near(v[4 + i] - v[5 + i], a));
  }
  near(F.spreadWeights(0.3, 0)[2], F.parabola(0.3)[2]);
  const line = F.front((x) => F.fixed(x, F.spreadWeights(0.5, 0.25)), 8, 40).slice(40, 48);
  const parabola = F.front((x) => F.fixed(x, F.parabola(0.5)), 8, 40).slice(40, 48);
  const two = (v: number[]) => v.map((x) => Math.round(x * 100) / 100);
  assert.deepEqual(two(line), [1, 1, 0.96, 0.86, 0.64, 0.36, 0.14, 0.04]);
  assert.deepEqual(two(parabola), [0.95, 1.06, 1.17, 0.99, 0.56, 0.21, 0.05, 0.01]);
  const wide = (v: number[]) => v.filter((x) => x > 0.1 && x < 0.9).length;
  const forty = [(x: number[]) => F.fixed(x, F.spreadWeights(0.5, 0.25)), (x: number[]) => F.fixed(x, F.parabola(0.5)), (x: number[]) => F.looks(x, 0.5)].map((s) => F.front(s, 40, 62));
  assert.deepEqual(forty.map(wide), [8, 4, 4]);
  near(Math.max(...forty[1]), 1.2, 0.005);
  for (const r of [0.1, 0.5, 0.9]) {
    const v = F.front((x) => F.looks(x, r), 40, 62);
    v.forEach((x, i) => assert.ok(x >= 0 && x <= 1 && (i === 0 || x <= v[i - 1] + 1e-15)));
  }
  assert.deepEqual([F.slope(0, -0.4), F.slope(-0.4, -0.1), F.slope(-0.1, -0.5), F.slope(0.2, -0.1)], [0, -0.1, -0.1, 0]);
});

test("a string: exact at the corners, and one question costs the product of two errors", () => {
  for (const { f, u } of L.LOADS) {
    for (const x of [0.2, 0.5, 0.8]) near(-(u(x + 1e-4) - 2 * u(x) + u(x - 1e-4)) / 1e-8, f(x), 1e-5);
    for (const at of [[0, 0.5, 1], [0, 0.1, 0.3, 0.7, 1]]) {
      const U = L.calculated(f, at);
      at.forEach((x, i) => near(U[i], u(x), 1e-7));
      for (const y of [0.15, 0.5, 0.62]) {
        const z = L.finger(y);
        const fine = [...new Set([...at, y])].sort((a, b) => a - b);
        const w = at.map(z);
        const two = L.slopeDistance(z, fine, fine.map((x) => L.polygon(at, w, x)), true);
        assert.ok(Math.abs(u(y) - L.polygon(at, U, y)) <= L.slopeDistance(u, at, U) * two * (1 + 1e-3) + 1e-7);
      }
    }
  }
  // Even load and m pieces: the error of the slopes is h/√12.
  near(L.slopeDistance(L.LOADS[0].u, [0, 0.5, 1], [0, 0.125, 0]), 0.5 / Math.sqrt(12), 1e-3);
});

test("a current: the calculated heights satisfy their equations, and the numbers of the reading", () => {
  for (const [e, m] of [[0.01, 10], [0.05, 10], [0.2, 7], [0.01, 2]]) {
    const [u, h] = [L.riverPieces(e, m), 1 / m];
    near(u[0], 0);
    near(u[m], 0);
    if (Math.abs(h - 2 * e) > 1e-12) for (let j = 1; j < m; j++) near((-e * (u[j - 1] - 2 * u[j] + u[j + 1])) / h + (u[j + 1] - u[j - 1]) / 2, h, 1e-8);
  }
  assert.deepEqual(L.riverPieces(0.01, 10).slice(6, 10).map((x) => Math.round(x * 100) / 100), [0.42, 1.02, 0.37, 1.6]);
  near(L.riverPieces(0.01, 2)[1], 12.5);
});

test("a triangle on a surface: the plane, and the bound with the best angle", () => {
  near(T.planeSlope(T.SURFACES[0].u, [[-0.1, 0], [0.1, 0], [0, 0.01]])![1], -1);
  for (const [k, { u }] of T.SURFACES.entries()) for (const t of [[[0, 0], [0.5, 0], [0, 0.4]], [[-0.4, 0.1], [0.5, 0], [0, 0.12]], [[0.3, 0.3], [0.31, -0.5], [-0.2, 0]]] as T.P[][]) {
    const [a, b] = T.planeSlope(u, t)!;
    near(u(t[1]) - u(t[0]), a * (t[1][0] - t[0][0]) + b * (t[1][1] - t[0][1]));
    near(u(t[2]) - u(t[0]), a * (t[2][0] - t[0][0]) + b * (t[2][1] - t[0][1]));
    near(T.angles(t).reduce((x, y) => x + y), 180);
    assert.ok(T.slopeError(k, t)! <= T.bound(k, t));
  }
  assert.equal(T.planeSlope(T.SURFACES[1].u, [[0, 0], [1, 1], [0.5, 0.5]]), null);
});
