// By numbers: what the pieces and the text say.
import assert from "node:assert/strict";
import * as X from "./math.js";
const same = assert.deepEqual, near = (a, b, e = 1e-9) => assert(Math.abs(a - b) <= e, `${a} is not near ${b}`);

// the witnesses: the honest one fits, the others do not
const [x, sq, less, abs, root, two] = [0, 1, 2, 3, 4, 5];
const fits = ({ answer: a }) => [a(x) ** 2 - a(sq), a(less) - a(x) + 1, a(root) ** 2 - a(abs), a(abs) ** 2 - a(sq), a(two) - a(abs) - a(x)].map((d) => Math.abs(d) < 1e-9);
same(fits(X.WITNESSES[2]), [true, true, true, true, true]);
same(fits(X.WITNESSES[1]), [true, true, false, true, true]);
assert(!fits(X.WITNESSES[0])[0] && !fits(X.WITNESSES[0])[2]);
same([X.WITNESSES[0].answer(x), X.WITNESSES[0].answer(sq)], [2, 5]);

// lines
for (let k = -20; k <= 20; k++) {
  const t = k / 10, [a, b] = X.LINES.map((l) => l.at(t));
  near(a[1] ** 2, a[0] ** 2 * (a[0] + 1)), near(b[1] ** 2, b[0] ** 3);
  for (const l of X.LINES) {
    const same = Array.from({ length: 41 }, (_, i) => (i - 20) / 10).filter((s) => s !== t && Math.hypot(l.at(s)[0] - l.at(t)[0], l.at(s)[1] - l.at(t)[1]) < 1e-9);
    assert.equal(same.length, l.says(t).startsWith("No other") ? 0 : 1);
  }
}

// numbers as functions
for (let n = 0; n <= 1000; n++) assert.equal(X.number(n % 7, n % 11, n % 13), n);
same([X.number(1, 0, 0), X.number(0, 1, 0), X.number(0, 0, 1)], [715, 364, 924]);
same([60 % 7, 60 % 11], [4, 5]);

// the map
same(X.PRIMES.map((p) => X.zeros([1, 0, 1], p).length), [1, 0, 2, 0, 0, 2, 2, 0]);
same([2, 3, 5, 7].map((p) => X.zeros([-1, 2], p)), [[], [2], [3], [4]]);
same(X.PRIMES.filter((p) => X.zeros([1, 0, 1], p).includes(7 % p)), [2, 5]);

// no gap without a meeting on finite planes
for (const p of [2, 3, 5, 7]) for (const f of X.MAPS) { const h = X.hits(f, p); assert.equal(h.some((v) => v > 1), h.some((v) => !v)); }
for (const p of [2, 3, 5, 7]) assert(X.hitsSay(X.MAPS[1], p).endsWith("none is missed."));
for (let p = 2; p <= 9; p++) for (const f of X.SWAPS) {
  for (let a = 0; a < p; a++) for (let b = 0; b < p; b++) same(X.apply(f, p, ...X.apply(f, p, a, b)), [a, b]);
  const n = X.fixed(f, p).length;
  assert.equal((p * p - n) % 2, 0);
  if (p % 2) assert(n > 0);
}
assert.equal(X.fixed(X.SWAPS[2], 2).length, 0);

// the map of July 2026, with fractions written over a common denominator
const F = (a, b, c) => { const u = 1 + a * b, w = 4 + 3 * a * b; return [u ** 3 * c + b * b * u * w, b + 3 * a * u * u * c + 3 * a * b * b * w, 2 * a - 3 * a * a * b - a ** 3 * c]; };
for (const z of [[0, 0, -0.25], [1, -1.5, 6.5], [-1, 1.5, 6.5]]) same(F(...z).map((v) => v + 0), [-0.25, 0, 0]);
{
  // the determinant exactly: polynomials with whole coefficients as maps from exponents, degrees below 40
  const add = (f, g, s = 1n) => { const h = new Map(f); for (const [k, v] of g) h.set(k, (h.get(k) ?? 0n) + s * v); return h; };
  const mul = (f, g) => { const h = new Map(); for (const [k, v] of f) for (const [l, w] of g) h.set(k + l, (h.get(k + l) ?? 0n) + v * w); return h; };
  const B = 100, X3 = [1, B, B * B], c = (n) => new Map([[0, BigInt(n)]]), v = X3.map((k) => new Map([[k, 1n]])), pr = (...f) => f.reduce(mul), su = (...f) => f.reduce((p, q) => add(p, q));
  const [a, b, z] = v, u = su(c(1), pr(a, b)), w = su(c(4), pr(c(3), a, b));
  const G = [su(pr(u, u, u, z), pr(b, b, u, w)), su(b, pr(c(3), a, u, u, z), pr(c(3), a, b, b, w)), su(pr(c(2), a), pr(c(-3), a, a, b), pr(c(-1), a, a, a, z))];
  const d = (f, i) => new Map([...f].flatMap(([k, n]) => { const e = Math.floor(k / X3[i]) % B; return e ? [[k - X3[i], n * BigInt(e)]] : []; }));
  const J = G.map((f) => [0, 1, 2].map((i) => d(f, i))), m2 = (r, s, i, j) => add(mul(J[r][i], J[s][j]), mul(J[r][j], J[s][i]), -1n);
  const D = add(add(mul(J[0][0], m2(1, 2, 1, 2)), mul(J[0][1], m2(1, 2, 0, 2)), -1n), mul(J[0][2], m2(1, 2, 0, 1)));
  same([...D].filter(([, n]) => n !== 0n), [[0, -2n]]);
}

// the circle on clocks, and the adjugate for three by three tables
for (const p of [3, 5, 7, 11, 13, 17]) { let n = 0, s = 0; for (let a = 0; a < p; a++) { if ((a * a + 1) % p === 0) s++; for (let b = 0; b < p; b++) if ((a * a + b * b) % p === 1) n++; } assert.equal(n, s ? p - 1 : p + 1); }
const minor = (A, r, c) => A.filter((_, i) => i !== r).map((q) => q.filter((_, j) => j !== c)), det = (A) => (A.length === 1 ? A[0][0] : A[0].reduce((s, v, j) => s + (j % 2 ? -v : v) * det(minor(A, 0, j)), 0)), adj = (A) => A.map((_, i) => A.map((_, j) => ((i + j) % 2 ? -1 : 1) * det(minor(A, j, i)) + 0));
for (let k = 0; k < 200; k++) { const A = [0, 1, 2].map(() => [0, 1, 2].map(() => Math.floor(Math.random() * 7) - 3)); same(adj(adj(A)), A.map((q) => q.map((v) => v * det(A) + 0))); }
for (let n = 2; n < 60; n++) { let ok = false; for (let i = 0; 2 * i <= n; i++) ok ||= (n - 2 * i) % 3 === 0; assert(ok); }
// one lie among five
{
  const P = [7, 11, 13, 17, 19];
  for (let k = 0; k < 60; k++) {
    const n = Math.floor(Math.random() * 1001), a = P.map((p) => n % p), i = Math.floor(Math.random() * 5), ok = [];
    a[i] = (a[i] + 1 + Math.floor(Math.random() * (P[i] - 1))) % P[i];
    for (let m = 0; m <= 1000; m++) if (P.filter((p, j) => m % p === a[j]).length >= 4) ok.push(m);
    same(ok, [n]);
  }
}
