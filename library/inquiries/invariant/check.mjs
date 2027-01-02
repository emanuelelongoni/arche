// By numbers: what the pieces and the text say.
import assert from "node:assert/strict";
import * as X from "./math.js";
const near = (a, b, e = 1e-9) => assert(Math.abs(a - b) <= e, `${a} is not near ${b}`);
const rnd = (n, r = 3) => Array.from({ length: n }, () => Array.from({ length: n }, () => Math.floor(Math.random() * (2 * r + 1)) - r));
const mul = (A, B) => A.map((r) => B[0].map((_, j) => r.reduce((s, x, k) => s + x * B[k][j], 0)));
const plus = (A, B, c = 1) => A.map((r, i) => r.map((x, j) => x + c * B[i][j])), tp = (A) => A[0].map((_, j) => A.map((r) => r[j])), sc = (A, c) => A.map((r) => r.map((x) => c * x));
const same = (A, B, e = 1e-9) => A.flat().forEach((x, i) => near(x, B.flat()[i], e));

// Sheets
const f = Math.sqrt(2), phi = (1 + Math.sqrt(5)) / 2;
near(X.moves.fold(f), f); near(X.moves.fold(1), 2); near(X.moves.fold(2), 1); near(X.moves.fold(X.moves.fold(1.3)), 1.3); near(X.moves.cut(phi), phi); near(X.moves.add(phi), phi);
{ let r = 1.1; for (let i = 0; i < 30; i++) r = X.moves.add(r); near(r, phi, 1e-9); }
near(1000 * 2 ** 0.25 / 4, 297.3, 0.05); near(1000 * 2 ** -0.25 / 4, 210.2, 0.05);

// Turn against mirror
for (let t = 0; t < 3000; t++) {
  const T = [0, 0, 0, 0].map(X.bell), { s, p, q, w } = X.parts(T), m = Math.hypot(p, q), l = X.lines(T), disc = (T[0] - T[3]) ** 2 + 4 * T[1] * T[2];
  X.table({ s, p, q, w }).forEach((x, i) => near(x, T[i])); assert.equal(X.keeps(T), disc >= 0); assert.equal(l.length, disc > 0 ? 2 : 0);
  const r = l.map((a) => { const v = [Math.cos(a), Math.sin(a)], u = X.act(T, v); near(v[0] * u[1] - v[1] * u[0], 0, 1e-7); return v[0] * u[0] + v[1] * u[1]; }).sort((a, b) => a - b);
  if (l.length) near(r[0], s - Math.sqrt(m * m - w * w), 1e-6), near(r[1], s + Math.sqrt(m * m - w * w), 1e-6);
}
{ const n = 400000; let a = 0, b = 0; const u = () => 2 * Math.random() - 1; for (let i = 0; i < n; i++) (a += X.keeps([0, 0, 0, 0].map(X.bell))), (b += X.keeps([u(), u(), u(), u()])); near(a / n, 1 / f, 0.004); near(b / n, 49 / 72, 0.004); }
assert(2 ** (-90 / 4) < 1 / 5e6);

// Derksen: the two pairs of maps commute, and the two equations
{ const C = (n) => [rnd(n), rnd(n)], cm = ([A, B], [D, E]) => [plus(mul(A, D), mul(B, E), -1), plus(mul(A, E), mul(B, D))], star = ([A, B]) => [tp(A), sc(tp(B), -1)], add = ([A, B], [D, E], c = 1) => [plus(A, D, c), plus(B, E, c)];
  for (let t = 0; t < 20; t++) { const n = 1 + (t % 4), A = C(n), H0 = C(n), H = add(H0, star(H0)), As = star(A);
    const L1 = (B) => add(cm(A, B), cm(B, As)).map((M) => sc(M, 0.5)), L2 = (B) => { const [x, y] = add(cm(A, B), cm(B, As), -1); return [sc(y, 0.5), sc(x, -0.5)]; };
    for (const M of [L1(H), L2(H)]) star(M).forEach((x, i) => same(x, M[i]));
    L1(L2(H)).forEach((x, i) => same(x, L2(L1(H))[i])); const [p, q] = L2(H); add(L1(H), [sc(q, -1), p]).forEach((x, i) => same(x, cm(A, H)[i]));
    const R = rnd(n), K0 = rnd(n), K = plus(K0, tp(K0), -1), M1 = (B) => plus(mul(R, B), mul(B, tp(R))), M2 = (B) => mul(mul(R, B), tp(R)); same(M1(M2(K)), M2(M1(K))); for (const Z of [M1(K), M2(K)]) same(tp(Z), sc(Z, -1)); } }

// Balls
for (const n of [3, 5]) for (let M = 0; M < 1 << n; M++) { const x = (s) => { let r = 1; for (let i = 0; i < n; i++) if ((M >> i) & 1) r *= (s >> i) & 1 ? 1 : -1; return r; }, size = M.toString(2).replace(/0/g, "").length; for (let s = 0; s < 1 << n; s++) { let t = 0; for (let i = 0; i < n; i++) t += x(s ^ (1 << i)) / n; near(t, (1 - (2 * size) / n) * x(s)); } }
near(0.98 ** 34, 0.503, 1e-3); near(0.98 ** 35, 0.493, 1e-3); assert.equal(String(2n ** 100n).length, 31);

// Fish
const bin = (n, k) => { let r = 1; for (let i = 0; i < k; i++) r = (r * (n - i)) / (i + 1); return r; }, fall = (x, k) => { let r = 1; for (let i = 0; i < k; i++) r *= x - i; return r; };
for (const N of [1, 2, 5, 9]) { const T = (g, x) => { let s = 0; for (let j = 0; j <= N; j++) s += bin(N, j) * (x / N) ** j * (1 - x / N) ** (N - j) * g(j); return s; }; for (let k = 0; k <= N; k++) { let L = 1; for (let i = 1; i < k; i++) L *= 1 - i / N; for (let x = 0; x <= N; x++) near(T((j) => fall(j, k), x), L * x ** k, 1e-6 * (1 + x ** k)); } for (let x = 0; x <= N; x++) near(T((j) => j * (N - j), x), (1 - 1 / N) * x * (N - x), 1e-9); }

// Kept subspaces modulo 2: all tables with up to 3 rows, and many with 4
for (const n of [1, 2, 3, 4]) { const l = X.subspaces(n); if (n === 4) assert.deepEqual(X.kept([0, 0, 0, 0].map(() => [0, 0, 0, 0]), l), [1, 15, 35, 15, 1]);
  const many = n < 4 ? 1 << (n * n) : 3000; for (let t = 0; t < many; t++) { const c = n < 4 ? t : Math.floor(Math.random() * 65536), T = Array.from({ length: n }, (_, i) => Array.from({ length: n }, (_, j) => (c >> (n * i + j)) & 1)), k = X.kept(T, l); assert.deepEqual(k, [...k].reverse()); } }

// The ant
{ let p = [1, 0, 0, 0, 0, 0, 0, 0], e = 0; for (let m = 1; m < 2000; m++) { const q = Array(8).fill(0); p.forEach((x, s) => { if (s !== 7) for (const b of [1, 2, 4]) q[s ^ b] += x / 3; }); e += m * q[7]; p = q; } near(e, 10, 1e-6); }
