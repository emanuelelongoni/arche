// By numbers: what the pieces and the text say.
import assert from "node:assert/strict";
import * as X from "./math.js";
const { PI, sin, cos, abs, sqrt, log } = Math, near = (a, b, e = 1e-9) => assert(abs(a - b) < e, `${a} is not ${b}`);

// the sums of sines
{ let hi = 0; for (let n = 1; n <= 60; n++) for (let i = 1; i < 700; i++) { const x = (PI * i) / 700, s = X.sines(n, x); assert(s > 0), (hi = Math.max(hi, s)); } assert(hi < 1.86 && hi > 1.8); near(X.sines(4000, 1), (PI - 1) / 2, 1e-3); }
for (const n of [3, 8]) for (let j = 1; j < n; j++) { const x = (2 * PI * j) / n; if (x < PI) { let s = 0; for (let k = 1; k <= n; k++) s += cos(k * x); near(2 * sin(x / 2) * s, sin((n + 0.5) * x) - sin(x / 2)); } }
for (let t = 0; t < 50; t++) { const a = Array.from({ length: 8 }, (_, i) => ((i * 7 + t * 13) % 17) / 17).sort((p, q) => q - p); if (a[0] > 0) for (let i = 1; i < 60; i++) assert(a.reduce((s, v, k) => s + (v * sin(((k + 1) * PI * i) / 60)) / (k + 1), 0) > 0); }

// equal steps
for (let n = 1; n < 9; n++) for (let k = -20; k <= 20; k++) { let re = 0, im = 0; for (let j = 0; j < n; j++) (re += cos((2 * PI * j * k) / n) / n), (im += sin((2 * PI * j * k) / n) / n); near(re, k % n === 0 ? 1 : 0), near(im, 0); }
{ const T = X.around(0.5, 20000); assert(X.right(X.around(0.5, 20), T) === 5 && X.right(X.around(0.5, 40), T) >= 10); for (const b of [0.5, 0.2]) { const q = (1 - b) / (1 + b), W = X.around(b, 20000); for (const k of [2, 5, 9]) assert(abs(X.around(b, 2 * k) - W) <= (2 * PI * (1 + b) * q ** k) / (1 - q ** k)); for (const t of [0.3, 1.2]) near(((1 + b) / 2) * Math.hypot(1 - q * cos(2 * t), q * sin(2 * t)), X.speed(b, t)); } }
{ const m = (n) => { let s = 0; for (let j = 0; j < n; j++) s += abs(sin((2 * PI * j) / n)); return s / n; }; near(m(100) - 2 / PI, (-2 * PI) / 3 / 1e4, 1e-6), near((m(100) - 2 / PI) / (m(200) - 2 / PI), 4, 0.01); }
near(2.9 * 8, 23.2), near((24 - 23.2) / 8, 0.1);

// shares of the drawn functions, against numerical integrals, and the bound by hills
for (const { p } of Object.values(X.shapes)) {
  let V = 0; for (let i = 1; i < p.length; i++) V += abs(p[i][1] - p[i - 1][1]);
  for (const n of [0, 1, 2, 7]) { let re = 0, im = 0; const M = 40000; for (let j = 0; j < M; j++) { const u = (j + 0.5) / M, h = X.height(p, u); (re += (h * cos(2 * PI * n * u)) / M), (im -= (h * sin(2 * PI * n * u)) / M); } const [a, b] = X.share(p, n); near(a, re, 1e-4), near(b, im, 1e-4); }
  for (let n = 1; n < 100; n++) assert(Math.hypot(...X.share(p, n)) <= V / (4 * n) + 1e-12);
}
{ const p = X.shapes.hills.p, c = Array.from({ length: 200 }, (_, n) => X.share(p, n)), worst = (w, N) => Math.max(...Array.from({ length: 300 }, (_, j) => abs(X.build(c, X.weights[w], N, (2 * PI * j) / 300) - X.height(p, j / 300)))); assert(worst("sum", 60) < 0.02 && worst("late", 60) < worst("mean", 60)); for (const N of [3, 8]) { let s = 0; for (let k = N; k < 2 * N; k++) s += X.build(c, X.weights.sum, k, 1) / N; near(s, X.build(c, X.weights.late, N, 1)); s = 0; for (let k = 0; k < N; k++) s += X.build(c, X.weights.sum, k, 1) / N; near(s, X.build(c, X.weights.mean, N, 1)); } }

// signs
const signs = (N) => Array.from({ length: N }, (_, n) => X.sign(n));
{ let P = [1], Q = [1]; for (let m = 0; m < 8; m++) { assert.deepEqual(P, signs(P.length)); for (const x of [0, 0.4, 2, 3]) { near(X.size(P, x) ** 2 + X.size(Q, x) ** 2, 2 * P.length, 1e-8), assert(X.size(P, x) <= sqrt(2 * P.length) + 1e-9); } [P, Q] = [[...P, ...Q], [...P, ...Q.map((v) => -v)]]; } }
for (const k of [1, 2, 3, 4]) { const N = 4 ** k, a = signs(N); assert.equal(a.reduce((s, v) => s + v), 2 ** k), assert.equal(a.filter((v) => v > 0).length, (N + 2 ** k) / 2); for (let j = 1; j <= N; j++) assert(X.top(a.slice(0, j), 200) <= (2 + Math.SQRT2) * sqrt(N)); }
{ const a = X.nearly(64), T = X.top(a); assert(T > 13 && T < 13.3 && T <= (1 + Math.SQRT2) * 8), near(X.size(X.first(a, 36, true), 0), 40.5), assert.equal(X.first(a, 36, true).filter((v) => v < 0).length, 0); let m = 0; for (let k = 1; k <= 64; k++) m = Math.max(m, X.top(X.first(a, k, false), 400)); assert(m < 19); }
near(X.top(Array(16).fill(1)), 16);

// the weight of the sums
for (const N of [1, 4, 20]) { near(X.weight(N, 0.7), 1 + 2 * Array.from({ length: N }, (_, k) => cos(0.7 * (k + 1))).reduce((a, b) => a + b)), assert(X.factor(N) <= 1 + log(2 * N + 1)); }
near(X.factor(10), 2.223, 1e-3), near(X.factor(1000), 4.07, 1e-3), near(X.factor(1e6), 6.87, 1e-2);
for (const x of [0.05, 0.5, 2, 3]) for (const N of [1, 2, 7, 30]) { const F = (sin((N * x) / 2) / sin(x / 2)) ** 2 / N; assert(F <= N + 1e-9 && F <= PI ** 2 / (N * x * x) + 1e-9); let s = 0; for (let j = 0; j < N; j++) s += X.weight(j, x) / N; near(s, F, 1e-9); }

// the twins
for (let n = 0; n < 300; n++) { const u = X.slow(n) - X.slow(n + 1), v = X.slow(n + 1) - X.slow(n + 2); assert(u > 0 && u >= v); }
for (const x of [0.05, 0.3, 1, 2, 3]) { assert(X.limit("cos", x) > 0); for (const k of ["cos", "sin"]) near(X.limit(k, x), X.twin(k, 20000, x), 0.05 + 0.055 / sin(x / 2)); }
{ const a = X.slow, N = 9, x = 1.1, F = (n) => (sin((n * x) / 2) / sin(x / 2)) ** 2 / n, u = (n) => a(n) - a(n + 1); let s = u(N - 1) * N * F(N) + a(N) * X.weight(N, x); for (let n = 0; n <= N - 2; n++) s += (u(n) - u(n + 1)) * (n + 1) * F(n + 1); near(s, 2 * X.twin("cos", N, x)); }
