// By numbers: what the pieces and the text say.
import assert from "node:assert/strict";
import * as X from "./math.js";
const near = (a, b, e = 1e-9) => assert(Math.abs(a - b) < e, `${a} is not ${b}`);
const same = (a, b, e = 1e-9) => near(X.size(X.add(a, X.times(-1, b))), 0, e);
const area = (f, a, b, n = 2000) => { const h = (b - a) / n; let s = f(a) + f(b); for (let i = 1; i < n; i++) s += (i % 2 ? 4 : 2) * f(a + i * h); return (s * h) / 3; };
let seed = 7;
const rnd = () => ((seed = (seed * 48271) % 2147483647) / 2147483647) * 2 - 1;
const ring = (n) => Array.from({ length: n }, () => [rnd(), rnd()]);
const minus = (a, b) => X.add(a, X.times(-1, b)), conj = ([x, y]) => [x, -y];

// midpoints: centre, triangle, parallelogram, the pentagon seen from the side
for (let n = 3; n < 9; n++) { const z = ring(n); same(X.centre(z), X.centre(X.midpoints(z))); }
{
  const z = ring(4), w = X.midpoints(z), v = X.midpoints(X.midpoints(w)), c = X.centre(z);
  same(X.add(w[0], w[2]), X.add(w[1], w[3]));
  w.forEach((p, j) => same(minus(v[j], c), X.times(0.5, minus(w[(j + 1) % 4], c))));
  const t = ring(3), m = X.midpoints(t);
  t.forEach((p, j) => same(minus(m[(j + 1) % 3], m[j]), X.times(0.5, minus(t[(j + 2) % 3], t[j]))));
}
for (let go = 0; go < 5; go++) {
  let z = ring(5);
  const c = X.shares(z), c0 = X.centre(z);
  z.forEach((p, j) => same(p, X.fromShares(c)[j]));
  for (let m = 1; m <= 40; m++) {
    z = X.midpoints(z);
    if (m < 25) continue;
    const s = Math.cos(Math.PI / 5) ** m;
    z.forEach((p, j) => same(X.times(1 / s, minus(p, c0)), X.add(X.mul(c[1], X.turn(m / 10 + j / 5)), X.mul(c[4], X.turn(-m / 10 - j / 5))), 1e-6));
    // each diagonal is parallel to the side opposite
    for (let j = 0; j < 5; j++) { const a = minus(z[(j + 1) % 5], z[j]), b = minus(z[(j + 2) % 5], z[(j + 4) % 5]); near((a[0] * b[1] - a[1] * b[0]) / (X.size(a) * X.size(b)), 0, 1e-5); }
  }
}
near(Math.cos(Math.PI / 5), 0.809, 1e-3); near(Math.cos((2 * Math.PI) / 5), 0.309, 1e-3);
assert.equal(Math.round((Math.cos(Math.PI / 5) / Math.cos((2 * Math.PI) / 5)) ** 10 / 1000), 15);
assert(Math.cos((2 * Math.PI) / 5) ** -10 > 125000 && Math.cos((2 * Math.PI) / 5) ** -10 < 127000);
for (const a of [[[2 / 3, 0], [1 / 3, 0]], [[1 / 3, 0], [1 / 3, 0], [0, 0], [0, 0], [1 / 3, 0]]]) assert(X.size(X.factor(a, 1, 5)) > 1.5 * X.size(X.factor(a, 2, 5)));

// factors, and a rule from its factors
for (let n = 3; n < 8; n++) {
  const a = ring(n), z = ring(n), c = X.shares(z), d = X.shares(X.rule(a, z));
  for (let k = 0; k < n; k++) same(d[k], X.mul(c[k], X.factor(a, k, n)));
  const want = ring(n), b = X.shares(want);
  for (let k = 0; k < n; k++) same(X.factor(b, k, n), want[k]);
}
// Napoleon, the areas, Petr, the square
for (let go = 0; go < 20; go++) {
  const z = ring(3), out = X.napoleon(z, true), inn = X.napoleon(z, false), side = (t, j) => X.size(minus(t[j], t[(j + 1) % 3]));
  for (const t of [out, inn]) for (const j of [1, 2]) near(side(t, j), side(t, 0));
  near(Math.abs(X.area(out)) - Math.abs(X.area(inn)), Math.abs(X.area(z)));
  const c = X.shares(z);
  near(X.area(z), (3 * Math.sqrt(3) / 4) * (X.size(c[1]) ** 2 - X.size(c[2]) ** 2));
  // outside: the centre and the third corner lie on different sides of each side
  z.forEach((p, j) => { const q = z[(j + 1) % 3], r = z[(j + 2) % 3], on = (s) => Math.sign((q[0] - p[0]) * (s[1] - p[1]) - (q[1] - p[1]) * (s[0] - p[0])); assert.equal(on(out[j]), -on(r)); assert.equal(on(inn[j]), on(r)); });
}
for (const n of [3, 4, 5, 6, 7]) {
  let a = ring(n), b = a;
  const c = X.shares(a);
  for (let k = 2; k < n; k++) a = X.tips(a, k);
  for (let k = n - 1; k > 1; k--) b = X.tips(b, k);
  a.forEach((p, j) => same(p, b[j]));
  const d = X.shares(a);
  same(d[0], c[0]);
  for (let k = 2; k < n; k++) near(X.size(d[k]), 0);
  assert(X.size(d[1]) > 1e-3);
}
{ const z = [[0, 0], [1, 0], [1, 1], [0, 1]], w = X.tips(z, 3); same(w[0], [0.5, -0.5]); X.tips(z, 2).forEach((p, j) => same(p, X.midpoints(z)[j])); }
{ const z = ring(5), m = X.midpoints(z); same(m.reduce((s, p, j) => X.add(s, X.times((-1) ** j, p)), [0, 0]), z[0]); }

// the camera
for (const l of [0.2, 1 / 3, 0.5, Math.SQRT1_2]) for (const n of [1, 2, 3, 5]) for (const x of [0.1, 0.77]) near(area((t) => Math.cos(2 * Math.PI * n * t), x - l / 2, x + l / 2) / l, X.camera(n, l) * Math.cos(2 * Math.PI * n * x), 1e-8);
near(X.camera(3, 0.5), -0.212, 1e-3);
near(X.camera(3, 1 / 3), 0);

// the function that hides from the powers
for (const n of [0, 1, 2]) {
  const f = (s) => 4 * s ** (4 * n + 3) * Math.exp(-s) * Math.sin(s), g = (s) => Math.abs(f(s));
  assert(Math.abs(area(f, 0, 120, 60000)) < 1e-9 * area(g, 0, 120, 60000));
}
// the hill
for (const N of [1, 3, 10, 40]) {
  near(area((t) => X.hill(N, t), 0, 1), 1, 1e-8);
  for (const n of [0, 1, 2, 5]) near(area((t) => X.hill(N, t) * Math.cos(2 * Math.PI * n * t), 0, 1), X.pascal(N, n), 1e-8);
  for (const d of [0.1, 0.2, 0.4]) assert(X.hill(N, d) <= (2 * N + 1) * Math.cos(Math.PI * d) ** (2 * N));
  for (const x of [0.2, 0.61]) near(area((t) => X.hill(N, t) * X.mountains(x - t), 0, 1, 8000), X.smoothed(N, x), 1e-4);
}
near(X.pascal(3, 1), 15 / 20); near(X.pascal(3, 3), 1 / 20); assert.equal(X.pascal(3, 4), 0);

// powers of two
{
  const first = [], c = Array(10).fill(0);
  for (let k = 0, p = 1n; k < 1000; k++, p *= 2n) { const d = +String(p)[0]; first.push(d); c[d]++; assert.equal(X.digit(k * X.doubling), d); }
  assert.deepEqual(first.slice(0, 20), [1, 2, 4, 8, 1, 3, 6, 1, 2, 5, 1, 2, 4, 8, 1, 3, 6, 1, 2, 5]);
  assert.equal(first.indexOf(7), 46); assert.equal(first.indexOf(9), 53); assert.equal(c[1], 301);
  assert.equal(2n ** 46n, 70368744177664n);
  near(X.due(7), 0.05799, 1e-5); near(X.doubling, 0.30103, 1e-5);
  assert(Array.from({ length: 40000 }, (_, k) => 10 ** ((k * X.doubling) % 1)).some((y) => y >= 2.026 && y < 2.027));
}

// canons: the law, and all patterns of three strokes on all small rings
const sets = (n, m, from = 0) => (m ? Array.from({ length: n - from }, (_, i) => i + from).flatMap((i) => sets(n, m - 1, i + 1).map((s) => [i, ...s])) : [[]]);
const gcd = (a, b) => (b ? gcd(b, a % b) : a);
for (const N of [6, 8, 9, 12]) for (const a of [2, 3, 4]) if (N % a === 0) for (const A of sets(N, a).filter((s) => s[0] === 0)) {
  let can = false;
  for (const B of sets(N, N / a).filter((s) => s[0] === 0)) {
    const flat = X.strokes(A, B, N).every((v) => v === 1);
    assert.equal(flat, Array.from({ length: N - 1 }, (_, k) => k + 1).every((k) => !X.loud(A, k, N) || !X.loud(B, k, N)));
    can ||= flat;
  }
  if (a === 3) { const g = gcd(A[1], A[2]), good = new Set(A.map((v) => (v / g) % 3)).size === 3; if (can) assert(good, `${A} on ${N}`); }
}
assert(X.strokes([0, 1, 6, 7], [0, 2, 4], 12).every((v) => v === 1));
// an endless canon of three strokes exists exactly if the remainders are right: the state decides, and every possible state is tried
for (let a = 1; a < 9; a++) for (let b = a + 1; b < 10; b++) {
  const g = gcd(a, b), good = new Set([0, (a / g) % 3, (b / g) % 3]).size === 3, stroke = 1 | (1 << a) | (1 << b);
  const on = (s) => (s & 1 ? s >> 1 : s & stroke ? -1 : (s | stroke) >> 1);
  let some = false;
  for (let start = 0; start < 2 ** b; start++) { let s = start; for (let n = 0; n < 1100 && s >= 0; n++) s = on(s); some ||= s >= 0; }
  assert.equal(some, good, `${a} ${b}`);
}
// the slowest drummer is never alone
{
  const share = (free, N, gaps) => {
    const j = free.indexOf(true);
    if (j < 0) { if (gaps.length > 1) assert(gaps.filter((d) => d === Math.max(...gaps)).length > 1); return; }
    for (let d = 1; d <= N; d++) if (N % d === 0) { const f = [...free]; let ok = true; for (let i = 0; i < N / d; i++) { const p = (j + i * d) % N; if (!f[p]) ok = false; f[p] = false; } if (ok) share(f, N, [...gaps, d]); }
  };
  for (const N of [4, 6, 8, 12]) share(Array(N).fill(true), N, []);
}

// undoing
near(17 * X.arc, 12.02, 1e-2); assert(1 / Math.abs(X.camera(17, X.arc)) > 550 && 1 / Math.abs(X.camera(17, X.arc)) < 600);
for (const x of [0.1, 0.5]) near(X.recovered(0)(x), X.pattern(X.wires)(x));
near(Math.cos(1.3) ** 2, 0.5 + 0.5 * Math.cos(2.6));

// the best ring
for (let n = 3; n < 9; n++) {
  for (let go = 0; go < 20; go++) {
    const z = ring(n), c = X.shares(z), S = z.reduce((s, p, j) => s + X.size(minus(z[(j + 1) % n], p)) ** 2, 0), t = Math.tan(Math.PI / n);
    const rest = c.reduce((s, v, k) => s + X.size(v) ** 2 * Math.sin((Math.PI * k) / n) * Math.sin((Math.PI * (k - 1)) / n), 0);
    near(S - 4 * t * X.area(z), (4 * n * rest) / Math.cos(Math.PI / n), 1e-8);
    assert(rest > 0);
  }
}
// powers of three halves
[0.5, 0.25, 0.375, 0.0625, 0.59375].forEach((v, i) => near(1.5 ** (i + 1) % 1, v));
