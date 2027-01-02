// By numbers: what the pieces and the text say.
import assert from "node:assert/strict";
import * as X from "./math.js";
const near = (a, b, e = 1e-9) => assert(Math.abs(a - b) <= e, `${a} is not near ${b}`);
const one = (n) => Array.from({ length: n }, (_, i) => Array.from({ length: n }, (_, j) => +(i === j)));
const mul = (A, B) => A.map((r) => B[0].map((_, j) => r.reduce((s, x, k) => s + x * B[k][j], 0))), plus = (A, B, c = 1) => A.map((r, i) => r.map((x, j) => x + c * B[i][j])), sc = (A, c) => A.map((r) => r.map((x) => c * x));
const pow = (A, m) => { let P = one(A.length); for (let B = A; m; m >>= 1, B = mul(B, B)) if (m & 1) P = mul(P, B); return P; };
const exp = (A) => { let P = one(A.length), S = P; for (let k = 1; k < 60; k++) (P = sc(mul(P, A), 1 / k)), (S = plus(S, P)); return S; };
const same = (A, B, e = 1e-9) => A.flat().forEach((x, i) => near(x, B.flat()[i], e));
const rnd = (n, r = 1) => Array.from({ length: n }, () => Array.from({ length: n }, () => r * (2 * Math.random() - 1)));

// Dogs
for (const [n, d] of [[3, 2 / 3], [4, 1], [6, 2]]) { near(1 / (1 - Math.cos((2 * Math.PI) / n)), d); let z = X.polygon(n), w = 0; const s = X.side(z); while (X.side(z) > 1e-7) (w += 1e-4 * X.side(z)), (z = X.chase(z, 1e-4)); near(w / s, d, 1e-3); }
{ let z = [[0, 0], [3, 1], [1, 5], [-2, 2]], b = 0; const P = (z) => Math.hypot(z[0][0] - z[2][0], z[0][1] - z[2][1], z[1][0] - z[3][0], z[1][1] - z[3][1]), d = (z) => Math.hypot(z[0][0] - z[1][0] + z[2][0] - z[3][0], z[0][1] - z[1][1] + z[2][1] - z[3][1]), p0 = P(z), d0 = d(z); for (let i = 0; i < 30000; i++) z = X.chase(z, 1e-4); near(P(z) / p0, Math.exp(-3), 1e-3); near(d(z) / d0, Math.exp(-6), 1e-4); }

// Tiny steps, determinants, a little of each in turn
for (let t = 0; t < 10; t++) { const n = 2 + (t % 2), A = rnd(n), B = rnd(n), N = 1 << 20; same(pow(plus(one(n), A, 1 / N), N), exp(A), 1e-4); same(pow(mul(exp(sc(A, 1 / N)), exp(sc(B, 1 / N))), N), exp(plus(A, B)), 1e-4); if (n === 2) { const E = exp(A); near(E[0][0] * E[1][1] - E[0][1] * E[1][0], Math.exp(A[0][0] + A[1][1])); } }

// The circle
for (const e of [0.1, 0.7, 1, Math.SQRT2, 1.9]) { let p = [1, 0.3]; const f = ([x, y]) => x * x - e * x * y + y * y, c = f(p); for (let i = 0; i < 200; i++) (p = X.inTurn(p, e)), near(f(p), c, 1e-9); near(2 - e * e, 2 * Math.cos(2 * Math.asin(e / 2))); }
{ let p = [1, 0]; const l = []; for (let i = 0; i < 6; i++) l.push(p), (p = X.inTurn(p, 1)); assert.deepEqual(l.map(String), ["1,0", "1,1", "0,1", "-1,0", "-1,-1", "0,-1"]); assert.equal(String(p), "1,0"); near(1.01 ** 31.5, 1.37, 0.005); }

// Pascal, slopes from values, neighbours
for (const t of [1, 0.5, -1, 0.35]) { const N = one(6).map((r, i) => r.map((_, j) => (i === j + 1 ? i : 0))); same(exp(sc(N, t)), X.pascal(t, 6), 1e-9); }
for (let k = 0; k < 4; k++) { const f = (x) => x ** k; near((-11 / 6) * f(0) + 3 * f(1) - 1.5 * f(2) + f(3) / 3, k === 1 ? 1 : 0); }
for (const x of [-2, 0, 0.3, 5]) { const F = (x) => x ** 3 - 1.5 * x * x + 0.25; near(F(x) + F(x + 1), 2 * x ** 3); }

// The chair, and going round
{ const a = Math.PI / 9; let c = [0, 0, 0]; for (let i = 0; i < 2; i++) c = X.turn(X.roll(X.turn(X.roll(X.turn(c, a), 60), -2 * a), -60), a); near(c[0], 0), near(c[1], 240 * Math.sin(a)), near(c[2], 0); }
for (let t = 0; t < 10; t++) { const A = rnd(3), B = rnd(3), s = 1e-3, R = mul(mul(exp(sc(A, s)), exp(sc(B, s))), mul(exp(sc(A, -s)), exp(sc(B, -s)))); same(sc(plus(R, one(3), -1), 1 / (s * s)), plus(mul(A, B), mul(B, A), -1), 0.05); }
{ const F = [[0, 0, 1], [0, 0, 0], [0, 0, 0]], J = [[0, -1, 0], [1, 0, 0], [0, 0, 0]]; same(mul(J, F), [[0, 0, 0], [0, 0, 1], [0, 0, 0]]); same(mul(F, J), sc(F, 0));
  const way = [[3, 0], [1, 2], [-2, 1], [-2, -3]], E = ([x, y]) => exp([[0, x, 0], [0, 0, y], [0, 0, 0]]); let M = one(3), p = [0, 0], q = 0; for (const [x, y] of way) (M = mul(M, E([x, y]))), (q += (p[0] * y - p[1] * x) / 2), (p = [p[0] + x, p[1] + y]); same(M, [[1, 0, q], [0, 1, 0], [0, 0, 1]]); near(q, 7); }

// The saddle
for (const a of [0.3, 1, 1.5, 3, 4.7]) { const c = [[1, 0], [0, 1]].map((e) => X.pull(X.push(e, a), a)); near(c[0][0] + c[1][1], 2 * Math.cos(a) * Math.cosh(a), 1e-9); near(c[0][0] * c[1][1] - c[0][1] * c[1][0], 1, 1e-9); }
near(Math.cos(1.875) * Math.cosh(1.875), -1, 1e-2); near(2 * Math.cos(3) * Math.cosh(3), -19.9, 0.05); near((1 - Math.cos(0.01) * Math.cosh(0.01)) / 1e-8, 1 / 6, 1e-3);
for (let a = 0.5; a < 1.85; a += 0.05) assert(!X.ride(a, 60, 2.4).lost, `a = ${a}`); for (const a of [2, 2.5, 3, 4]) assert(X.ride(a, 60, 2.4).lost);

// Two counts
for (const [a, b] of [[0.3, 0.2], [0.9, 0.05], [0, 0.4]]) { const [p, q] = X.rates(a, b); same(exp([[-p, p], [q, -q]]), [[1 - a, a], [b, 1 - b]]); } assert.equal(X.rates(0.5, 0.5), null);

// The rod
{ let u = Array.from({ length: 40 }, (_, j) => +(j > 13 && j < 26)); const w = X.backward(u, 0.7); X.forward(w, -0.7).forEach((x, j) => near(x, u[j])); const big = (f, r, n = 300) => { let v = u; for (let i = 0; i < n; i++) v = f(v, r); return Math.max(...v.map(Math.abs)); }; assert(big(X.forward, 0.48) < 1 && big(X.forward, 0.56) > 1000 && big(X.backward, 1) < 1); assert.equal(Math.ceil(100 / Math.log(10)), 44); }
