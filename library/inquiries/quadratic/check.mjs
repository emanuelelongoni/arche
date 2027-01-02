// By numbers: what the pieces and the text say.
import assert from "node:assert/strict";
import * as X from "./math.js";
const near = (a, b, e = 1e-9) => assert(Math.abs(a - b) <= e, `${a} is not near ${b}`);
const U = () => 2 * Math.random() - 1;

// Signs
assert.deepEqual(X.signs([[1, 3], [3, 1]]), [1, 1, 0]); assert.deepEqual(X.signs([[1, 1], [1, 1]]), [1, 0, 1]);
for (let t = 0; t < 200; t++) { const n = 4, s = [1, 1, -1, 0].map((x) => (Math.random() < 0.3 ? -x : x)), P = Array.from({ length: n }, () => Array.from({ length: n }, () => 2 * U())), A = P.map((_, i) => P.map((_, j) => s.reduce((z, x, k) => z + x * P[k][i] * P[k][j], 0))); assert.deepEqual(X.signs(A), [s.filter((x) => x > 0).length, s.filter((x) => x < 0).length, 1]); }
for (const [x, y] of [[1, 2], [-3, 5]]) { assert.equal(x * x + 6 * x * y + y * y, 2 * (x + y) ** 2 - (x - y) ** 2); assert.equal((x + 2 * y) ** 2 + (2 * x - y) ** 2, 5 * (x * x + y * y)); assert.equal(10 * x * x + 14 * x * y + 5 * y * y, (x + y) ** 2 + (3 * x + 2 * y) ** 2); }

// Distances
const D = (r, s) => [[0, r, r, r], [r, 0, s, s], [r, s, 0, s], [r, s, s, 0]];
assert.equal(X.badTriangle(D(4, 7)), null); assert.deepEqual(X.signs(X.distances(D(4, 7))), [2, 1, 0]); assert.deepEqual(X.signs(X.distances(D(3, 4))), [3, 0, 0]);
for (const r of [1, 2, 3]) for (let t = 0; t < 50; t++) { const p = Array.from({ length: 4 }, () => Array.from({ length: r }, U)), d = p.map((a) => p.map((b) => Math.hypot(...a.map((x, i) => x - b[i])))); assert.deepEqual(X.signs(X.distances(d)), [r, 0, 3 - r]); }

// The clock
for (let t = 0; t < 200; t++) { const v = [1 + Math.random(), U()], w = [1 + Math.random(), U()], b = v[0] * w[0] - v[1] * w[1]; assert(b > 0 && X.clock(v[0] + w[0], v[1] + w[1]) >= X.clock(...v) + X.clock(...w) - 1e-12); const k = 1.7, [T, x] = v, a = k * (T + x), c = (T - x) / k; near(((a + c) / 2) ** 2 - ((a - c) / 2) ** 2, T * T - x * x); }

// Roots: from chosen zeros
for (let t = 0; t < 300; t++) { const a = 2 * U(), b = 2 * U(), three = t % 2, p = three ? a * b - (a + b) ** 2 : b * b - 3 * a * a, q = three ? a * b * (a + b) : 2 * a * (a * a + b * b); const H = X.hermite(p, q), det = -4 * p ** 3 - 27 * q * q; if (Math.abs(det) < 1e-3) continue; assert.deepEqual(X.signs(H), three ? [3, 0, 0] : [2, 1, 0]); assert.equal(det > 0, !!three);
  const [r0, r1, r2] = H; near(r0[0] * (r1[1] * r2[2] - r1[2] * r2[1]) + r0[2] * (r1[0] * r2[1] - r1[1] * r2[0]), det, 1e-6); }
assert.deepEqual(X.signs(X.hermite(-3, 2)), [2, 0, 1]); assert.deepEqual(X.signs(X.hermite(0, 0)), [1, 0, 2]);

// The vote, for all parties of up to five guests and many of six
for (const m of [1, 2, 3, 4, 5, 6]) { const all = []; for (let i = 0; i < m; i++) for (let j = i + 1; j < m; j++) all.push([i, j]);
  for (let t = 0; t < (m < 6 ? 1 << all.length : 1500); t++) { const c = m < 6 ? t : Math.floor(Math.random() * 32768), pr = all.filter((_, k) => (c >> k) & 1), s = 2 * X.even(m, pr) - 2 ** m; assert(s === 0 || (Number.isInteger(Math.log2(Math.abs(s))) && Math.abs(s) >= 2 ** (m / 2) && Math.abs(s) <= 2 ** m)); } }
{ const S = [1, 2, 3, 4, 5, 6, 7, 8].map((m) => { const all = []; for (let i = 0; i < m; i++) for (let j = i + 1; j < m; j++) all.push([i, j]); return 2 * X.even(m, all) - 2 ** m; }); assert.deepEqual(S, [2, 2, 0, -4, -8, -8, 0, 16]); }
{ // k + k and h + h
  const q = ([a, b, c, d]) => (a + a * b + b + c + c * d + d) % 2, add = (v, w) => v.map((x, i) => (x + w[i]) % 2), b = (v, w) => (q(add(v, w)) + q(v) + q(w)) % 2, B = [[1, 0, 1, 0], [0, 1, 1, 0], [1, 1, 0, 1], [1, 1, 1, 1]]; B.forEach((v) => assert.equal(q(v), 0)); assert.deepEqual(B.map((v) => B.map((w) => b(v, w))), [[0, 1, 0, 0], [1, 0, 0, 0], [0, 0, 0, 1], [0, 0, 1, 0]]); }

// Whole numbers: fifteen; the lowest place; the river
for (let t = 1; t < 12; t++) for (let a = 0; a * a <= 15 * t * t; a++) for (let b = a; a * a + b * b <= 15 * t * t; b++) assert(!Number.isInteger(Math.sqrt(15 * t * t - a * a - b * b)));
for (let a = 1; a < 7; a++) for (let c = a; c < 9; c++) for (let h = 0; h <= a; h++) { const l = []; for (let x = -6; x <= 6; x++) for (let y = -6; y <= 6; y++) if (x || y) l.push([X.at([a, h, c], [x, y]), y]); assert.equal(Math.min(...l.map((z) => z[0])), a); assert.equal(Math.min(...l.filter((z) => z[1]).map((z) => z[0])), c); }
for (const [d, sol] of [[2, [3, 2]], [3, [2, 1]], [7, [8, 3]], [13, [649, 180]]]) { const q = [1, 0, -d]; let b = [[1, 0], [0, 1]], n = 0; const key = ([u, w]) => [X.at(q, u), X.at(q, w), X.at(q, X.plus(u, w))].join(), k0 = key(b); do (b = X.downstream(q, b)), n++; while (key(b) !== k0 && n < 1000); assert.equal(key(b), k0); assert.deepEqual(b[0], sol); }
for (const r of Object.values(X.roads)) { const b = r([[2, 1], [1, 1]]); assert.equal(Math.abs(b[0][0] * b[1][1] - b[0][1] * b[1][0]), 1); }

// Problems
for (const n of [2, 3, 5]) { assert.deepEqual(X.signs(Array.from({ length: n }, (_, i) => Array.from({ length: n }, (_, j) => +(i !== j)))), [1, n - 1, 0]); const N = n * n, T = Array.from({ length: N }, (_, i) => Array.from({ length: N }, (_, j) => +(Math.floor(i / n) === j % n && Math.floor(j / n) === i % n))); assert.deepEqual(X.signs(T), [(n * (n + 1)) / 2, (n * (n - 1)) / 2, 0]); }
