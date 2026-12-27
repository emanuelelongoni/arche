// By numbers: what the pieces and the text say.
import assert from "node:assert/strict";
import * as X from "./math.js";
const near = (a, b, e = 1e-9) => assert(Math.abs(a - b) <= e * Math.max(1, Math.abs(a), Math.abs(b)), `${a} is not ${b}`);
const cos = (k, n) => 2 * Math.cos((2 * Math.PI * k) / n);
const at = (c, x) => c.reduce((v, k) => v * x + k, 1); // xⁿ + c[0]xⁿ⁻¹ + …
const divisors = (n) => Array.from({ length: Math.abs(n) }, (_, i) => i + 1).filter((d) => n % d === 0).flatMap((d) => [d, -d]);
/** Whole numbers that solve xⁿ + … = 0, if all coefficients are whole. */
const wholes = (c) => [...(c.at(-1) === 0 ? [0] : []), ...divisors(c.at(-1) || c.at(-2) || 1)].filter((x) => at(c, x) === 0);
const rnd = (n) => Math.floor(Math.random() * (2 * n + 1)) - n;

// the figure with the parallel, and the world of the other person
for (let k = 0; k < 200; k++) {
  const A = [0, 0], B = [1, 0], P = [Math.random() * 4 - 2, 1 + Math.random()], h = 0.2 + Math.random() / 2;
  const c = X.cross(P, A, [0, h], [1, h]), d = X.cross(P, B, [0, h], [1, h]), q = X.cross(A, d, B, c), m = X.cross(P, q, A, B);
  near(m[0], 0.5), near(m[1], 0);
  // read backwards: from the middle one gets the parallel
  const M = [0.5, 0], p = [Math.random(), 0.5 + Math.random()], s = X.add(A, p, 1.3 + Math.random()), Q = X.cross(s, M, B, p), R = X.cross(A, Q, s, B);
  near(R[1], p[1]);
}
{
  // points with fractional weights: a crossing has the weights that the cross product of the cross products gives
  const A = [0, 0], B = [1, 0], C = [0.3, 0.9];
  const x3 = (a, b) => [a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0]];
  for (let k = 0, n = 0; n < 200 && k < 5000; k++) {
    const w = Array.from({ length: 4 }, () => [rnd(6), rnd(6), rnd(6)]), r = x3(x3(w[0], w[1]), x3(w[2], w[3]));
    if ([...w, r].some(([x, y, z]) => Math.abs(x + Math.SQRT2 * y + z) < 1e-6)) continue;
    const p = X.cross(...w.map((t) => X.balance(A, B, C, t)));
    if (!p) continue;
    const q = X.balance(A, B, C, r);
    near(p[0], q[0], 1e-5), near(p[1], q[1], 1e-5), n++;
  }
}
// calculating with parallels
for (let k = 0; k < 100; k++) {
  const a = rnd(9) + 0.5, b = rnd(9) + 0.25, dir = (p) => X.add(p, [a, -1]);
  near(X.cross([0, b], dir([0, b]), [0, 0], [1, 0])[0], a * b, 1e-7);
  near(X.cross([1, 0], dir([1, 0]), [0, 0], [0, 1])[1], 1 / a, 1e-7);
  near(X.cross([a, 1], [a + b, 0], [0, 0], [1, 0])[0], a + b, 1e-7);
}
// Carlyle
assert.deepEqual(X.carlyle(5, 6), [2, 3]);
assert.deepEqual(X.carlyle(2, 3), []);
for (let k = 0; k < 100; k++) {
  const s = rnd(9), p = rnd(9);
  for (const x of X.carlyle(s, p)) near(Math.hypot(x - s / 2, (1 + p) / 2), Math.hypot(s, 1 - p) / 2);
}
near(X.carlyle(0, -7)[1], Math.sqrt(7));
near(Math.cbrt(2) ** 2, Math.cbrt(4)), near(Math.cbrt(4) ** 2, 2 * Math.cbrt(2));
// the pentagon and its twin
{
  const [w, z] = X.carlyle(-1, -1);
  near(z / 2, cos(1, 5) / 2), near(w / 2, cos(2, 5) / 2), near(z, (Math.sqrt(5) - 1) / 2);
  for (const [x, k] of [[z, 1], [w, 2]]) {
    const c = [x / 2, Math.sqrt(1 - (x * x) / 4)], r = X.round(c, 5);
    near(c[1], Math.sin((2 * Math.PI * k) / 5));
    r.forEach((p, i) => (near(p[0], cos(k * i, 5) / 2), near(p[1], Math.sin((2 * Math.PI * k * i) / 5))));
  }
  near(4 * Math.sin((2 * Math.PI) / 5), Math.sqrt(10 + 2 * Math.sqrt(5))), near((1 + Math.sqrt(5)) ** 2 + 4, 10 + 2 * Math.sqrt(5));
}
// cubic equations: the solutions, and no whole number among them
for (const [c, z] of [[[0, 0, -2], [Math.cbrt(2)]], [[0, -3, -1], [cos(1, 18)]], [[1, -2, -1], [cos(1, 7), cos(2, 7), cos(3, 7)]], [[1, -4, 1], [0, 1, 2].map((i) => X.sum(13, X.groups(13, 5)[[0, 1, 2][i]]))], [[5, 0, 20], []]]) {
  z.forEach((x) => near(at(c, x), 0, 1e-9));
  assert.deepEqual(wholes(c), []);
}
assert.deepEqual([1, 2, 4, 5, 10, 20].map((x) => at([5, 0, 20], -x)), [24, 32, 36, 20, -480, -5980]);
// the alley
{
  let [lo, hi] = [0.5, 1.9];
  for (let k = 0; k < 80; k++) X.ladders((lo + hi) / 2).h > 1 ? (lo = (lo + hi) / 2) : (hi = (lo + hi) / 2);
  const { A, B } = X.ladders(lo);
  assert.equal(lo.toFixed(2), "1.23");
  near(at([-2, -5, 10, -5], A), 0, 1e-8), near(B, A / (A - 1)), near(A * A - B * B, 5);
  assert.deepEqual(wholes([-2, -5, 10, -5]), []);
}
// four solutions in pairs: the cubic equation of theta
for (const c of [[-2, -5, 10, -5], [-2, -7, 18, -9], [0, -2, 0, -1], [0, -10, 0, 1]]) {
  const z = X.zeros(c), [a, b, e, d] = c;
  z.forEach((x) => near(Math.hypot(...c.reduce((v, k) => X.add(X.mul(v, x), [k, 0]), [1, 0])), 0, 1e-7));
  const g = [-b, a * e - 4 * d, -(a * a * d - 4 * b * d + e * e)], t = X.ways.map((w) => X.theta(z, w));
  t.forEach((x) => near(Math.hypot(...g.reduce((v, k) => X.add(X.mul(v, x), [k, 0]), [1, 0])), 0, 1e-6));
  const whole = t.filter((x) => Math.abs(x[1]) < 1e-7 && Math.abs(x[0] - Math.round(x[0])) < 1e-7).length;
  assert.equal(whole, c[3] === -5 ? 0 : c[1] === -2 ? 1 : 3);
  if (c[3] === -5) assert.deepEqual(g.map((x) => x + 0), [5, 0, 20]);
  if (c[1] === -7) assert.equal(at(g, 2), 0);
}
// 17 corners
{
  const same = (a, b) => assert.deepEqual([...a].sort((x, y) => x - y), [...b].sort((x, y) => x - y)), mod = (l, m, p) => l.map((x) => (x * m) % p);
  const sums = (a, b, p) => a.flatMap((x) => b.map((y) => (x + y) % p)), count = (l) => l.reduce((o, k) => ((o[k] = (o[k] ?? 0) + 1), o), {});
  const [a, b] = X.groups(17, 2);
  assert.deepEqual(a, [1, 2, 4, 8, 16, 15, 13, 9]), same(b, [3, 6, 12, 7, 14, 11, 5, 10]), same(mod(a, 3, 17), b);
  for (let m = 2; m < 17; m++) if (X.groups(17, m).length === 2) assert([2, 8, 9, 15].includes(m)), same(X.groups(17, m)[0], a);
  const c = count(sums(a, b, 17));
  assert.equal(Object.keys(c).length, 16), Object.values(c).forEach((n) => assert.equal(n, 4));
  const [f, f2, f3, f4] = [[1, 4, 16, 13], [2, 8, 15, 9], [3, 12, 14, 5], [6, 7, 11, 10]];
  same(sums(f, f2, 17), Array.from({ length: 16 }, (_, i) => i + 1));
  same(sums(f, f3, 17), [...f, ...f, ...f2, ...f4]);
  same(sums([1, 16], [4, 13], 17), f3);
  near(X.sum(17, a), (Math.sqrt(17) - 1) / 2);
  const stars = new Set();
  for (const i of [0, 1]) for (const j of [0, 1]) for (const k of [0, 1]) {
    const s = X.seventeen([i, j, k]);
    near(s.t, cos(s.star, 17)), stars.add(s.star);
  }
  assert.equal(stars.size, 8), assert.equal(X.seventeen([1, 1, 1]).star, 1);
  // 13 corners
  const [u, v, w] = [[1, 5, 8, 12], [2, 3, 10, 11], [4, 6, 7, 9]];
  same(sums(u, v, 13), [...u, ...v, ...v, ...w]), same(mod(u, 2, 13), v), same(mod(v, 2, 13), w), same(mod(w, 2, 13), u);
  same(sums([1, 12], [5, 8], 13), w);
  const [U, V, W] = [u, v, w].map((g) => X.sum(13, g));
  near(U * V, V - 1), near(U * V * W, -1), near(X.carlyle(U, W)[1], cos(1, 13));
  assert(U.toFixed(4) === "0.2739" && W.toFixed(4) === "-2.6511");
}
// powers of 3 run through everything modulo 17, and x + 1 divides x^u + 1
assert.equal(new Set(Array.from({ length: 16 }, (_, k) => 3 ** k % 17)).size, 16);
// folds
for (let k = 0; k < 200; k++) {
  const a = rnd(5), b = rnd(5), t = Math.random() * 4 - 2, c = -(t ** 3 + a * t * t + b * t);
  if (Math.abs(c) < 0.01) continue;
  const p = X.fold(a, t, [a, 1]), q = X.fold(a, t, [c, b]);
  near(p[0], a + 2 * t), near(p[1], -1), near(q[0], -c, 1e-7);
}
for (const k of [1, 2, 3]) near(X.fold(1, cos(k, 7), [-1, -2])[0], 1);
// Archimedes
for (const d of [5, 17, 29]) {
  const r = (d * Math.PI) / 180, D = [-2 * Math.cos(r), 0], C = [-Math.cos(r), Math.sin(r)], B = [Math.cos(3 * r), Math.sin(3 * r)];
  near((C[0] - D[0]) * (B[1] - D[1]), (C[1] - D[1]) * (B[0] - D[0]));
}
// the coin and the stick
for (const a of [0.1, 1, 2, 7]) near(X.height((a - 1) / (a + 1)), (2 * Math.sqrt(a)) / (a + 1));
{
  const y = X.height(Math.SQRT2 - 1);
  assert(y.toFixed(3) === "0.910" && X.height(-1 - Math.SQRT2) === null), near(y ** 4 + 4 * y * y - 4, 0);
}
// near, and nearly whole
{
  let x = 1;
  for (let k = 0; k < 5; k++) x = Math.sqrt(Math.sqrt(2 * x));
  assert(String(x).startsWith("1.2596"));
  assert((Math.log(2) / 3) * 4 ** -20 * Math.cbrt(2) * 1000 < 1e-9); // in millimetres
  let [p, q] = [1n, 0n];
  for (let k = 0; k < 10; k++) [p, q] = [p + 2n * q, p + q];
  assert.equal(2n * p, 6726n), assert((1 + Math.SQRT2) ** 10 < 6726 && (1 + Math.SQRT2) ** 10 > 6725.9998);
  assert(((Math.SQRT2 - 1) ** 20).toFixed(8) === "0.00000002");
}
// the crate
{
  const s = 1 + Math.sqrt(10), [x, y] = X.carlyle(s, s);
  near(1 / x + 1 / y, 1), near(x * x + y * y, 9), near(at([-2, -7, 18, -9], x), 0, 1e-8);
  assert(y.toFixed(3) === "2.492" && x.toFixed(3) === "1.670");
}
near(1 / 3 - 2 / 7, 1 / 21), near(2 / 5 - 1 / 3, 1 / 15);
// degrees
for (let n = 1; n < 360; n++) if (n % 3) assert((n % 3 === 1 ? 20 : 10) * (n % 3) === 20);
