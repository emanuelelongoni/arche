// By numbers: what the pieces and the text say.
import assert from "node:assert/strict";
import * as X from "./math.js";
const near = (a, b, e = 1e-9) => assert(Math.abs(a - b) <= e, `${a} is not near ${b}`);
const PI = Math.PI;
/** An integral by many middle values. */
const sum = (f, a, b, n = 20000) => ((w) => Array.from({ length: n }, (_, i) => f(a + (i + 0.5) * w)).reduce((s, v) => s + v, 0) * w)((b - a) / n);

// steps
for (const { f, all } of Object.values(X.curves)) for (const n of [1, 2, 7, 60]) {
  const [low, high] = X.steps(f, n);
  assert(low <= all && all <= high);
  near(high - low, 1 / n);
}
near(sum(X.curves.circle.f, 0, 1), X.curves.circle.all, 1e-6);
// bodies: exact volumes, and where three cuts are enough
for (const [k, b] of Object.entries(X.bodies)) {
  near(sum((z) => X.cut(b, z), -1, 1), b.all, 1e-6);
  const right = Math.abs(X.three(b) - b.all) < 1e-9;
  assert.equal(right, ["ball", "cone", "ring"].includes(k), k);
}
near(X.three(X.bodies.barrel) - X.bodies.barrel.all, (4 / 15) * PI * 0.16);
// the drilled ball and the crossing pipes
for (const R of [3, 5, 6371]) near(sum((z) => PI * (R * R - z * z - (R * R - 9)), -3, 3), 36 * PI, 1e-3);
near(36 * PI, 113.1, 0.01);
near(sum((z) => 4 * (1 - z * z), -1, 1), 16 / 3, 1e-6);
// under 1/x
for (const [a, b] of [[2, 3], [1.5, 4]]) near(sum((x) => 1 / x, 1, a), sum((x) => 1 / x, b, a * b), 1e-6);
for (const n of [1, 5, 100, 1000]) assert((1 + 1 / n) ** n < Math.E && Math.E < (1 + 1 / n) ** (n + 1));
assert(1.01 ** 100 > 2.704 && 1.01 ** 101 < 2.732);
for (const n of [3, 50]) {
  let s = 0;
  for (let k = 1; k <= n; k++) s += 1 / (n + k);
  assert(s < Math.log(2) && Math.log(2) - s < 1 / (2 * n));
}
// tangents: the segment has the direction of the curve, and the swept area is that of the cluster
for (const [k, s] of Object.entries(X.sweeps)) {
  for (let i = 1; i < 60; i++) {
    const t = i / 60, h = 1e-5, a = s.at(t - h), b = s.at(t + h), d = [b[0] - a[0], b[1] - a[1]], g = s.angle(t);
    near((d[0] * Math.sin(g) - d[1] * Math.cos(g)) / Math.hypot(...d), 0, 1e-4);
    if (k === "dog") near(X.tip(s, t)[1], 0, 1e-9);
    if (k === "arch") near(X.tip(s, t)[1], 2, 1e-9), near(X.tip(s, t)[0], 2 * PI * t, 1e-9);
  }
  const turn = Math.abs(sum((t) => s.long(t) ** 2 / 2, 0, 1) * (s.angle(1) - s.angle(0)));
  near(turn, s.all, k === "dog" ? 0.013 : 1e-6);
}
near(sum((u) => (1 - Math.cos(u)) ** 2, 0, 2 * PI), 3 * PI, 1e-6);
// wires: the same length, and the same mean
for (const [k, w] of Object.entries(X.wires)) {
  near(w.slice(1).reduce((s, p, i) => s + Math.hypot(p[0] - w[i][0], p[1] - w[i][1]), 0), PI, k === "circle" ? 1e-3 : 1e-9);
  let n = 0;
  const A = 720, B = 400;
  for (let i = 0; i < A; i++) for (let j = 0; j < B; j++) n += X.crossed(k, (2 * PI * (i + 0.5)) / A, (j + 0.5) / B);
  near(n / A / B, 2, 0.01);
}
near(2 / PI, 0.64, 0.004);
// the cube and its shadow
{
  let s = 0, all = 0;
  for (let i = 0; i < 400; i++) for (let j = 0; j < 400; j++) {
    const z = -1 + (i + 0.5) / 200, a = (2 * PI * (j + 0.5)) / 400, r = Math.sqrt(1 - z * z), v = Math.abs(z) + r * (Math.abs(Math.cos(a)) + Math.abs(Math.sin(a)));
    s += v;
    all++;
    assert(v <= Math.sqrt(3) + 1e-9 && v >= 1 - 1e-9);
  }
  near(s / all, 1.5, 1e-3);
  // the drawn faces have the shadows that are said
  const size = (c) => Math.abs(c.reduce((t, [x, y], i) => t + x * c[(i + 1) % 4][1] - y * c[(i + 1) % 4][0], 0)) / 2;
  for (const [a, b] of [[0, 0], [0.4, 1.1], [PI / 4, Math.acos(1 / Math.sqrt(3))]]) for (const f of X.cube(a, b)) near(size(f.corners), f.size);
  near(X.cube(PI / 4, Math.acos(1 / Math.sqrt(3))).reduce((t, f) => t + f.size, 0), Math.sqrt(3));
}
// the lantern: the formula against the triangles, and three ways to the limit
for (const [m, n] of [[3, 1], [6, 4], [9, 30]]) {
  let s = 0;
  const area = (a, b, c) => ((u, v) => Math.hypot(u[1] * v[2] - u[2] * v[1], u[2] * v[0] - u[0] * v[2], u[0] * v[1] - u[1] * v[0]) / 2)(b.map((t, i) => t - a[i]), c.map((t, i) => t - a[i]));
  for (let k = 0; k < n; k++) for (let i = 0; i < m; i++) {
    const o = k % 2;
    s += area(X.knot(m, n, k, i), X.knot(m, n, k, i + 1), X.knot(m, n, k + 1, i + o));
    s += area(X.knot(m, n, k + 1, i), X.knot(m, n, k + 1, i + 1), X.knot(m, n, k, i + 1 - o));
  }
  near(s, X.lantern(m, n), 1e-9);
}
near(X.lantern(1000, 1000), 2 * PI, 1e-3);
assert(X.lantern(100, 1e6) > 1000);
near(2 * PI, 6.283, 1e-3);
// the problems
{
  const R = 1, P = [0.35, 0.2], far = (a) => ((b) => -b + Math.sqrt(b * b + R * R - P[0] ** 2 - P[1] ** 2))(P[0] * Math.cos(a) + P[1] * Math.sin(a));
  let one = 0;
  for (let k = 0; k < 4; k++) one += sum((a) => far(a) ** 2 / 2, 0.3 + (k * PI) / 2, 0.3 + (k * PI) / 2 + PI / 4);
  near(one, PI / 2, 1e-6);
  near(sum((x) => 1 / (1 + Math.tan(x) ** Math.SQRT2), 0, PI / 2), PI / 4, 1e-6);
  const T = (Math.sqrt(5) - 1) / 2;
  near(Math.log((T + 1) / T), 2 * Math.log((T + 2) / (T + 1)));
  near(T * 60, 37, 0.1);
}
console.log("riemann-integral: all numbers agree");
