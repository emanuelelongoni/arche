// The mathematics of the text and of the pieces. Run by docs/proposals/inquiries/workshop/check.mjs.
import assert from "node:assert/strict";
import * as X from "./math.js";
const ok = (x, why) => assert.ok(x, why), same = (a, b) => assert.deepEqual(a, b), near = (a, b, e = 1e-8) => assert.ok(Math.abs(a - b) < e * Math.max(1, Math.abs(a), Math.abs(b)), `${a} ${b}`);
const range = (a, b) => Array.from({ length: b - a + 1 }, (_, i) => a + i);

// three presses, the family, the parts
for (const x of [2, 5, -3.7, 0.31, 1.2]) { near(X.key(X.key(X.key(x))), x); const s = X.sumOf(x); for (const y of [x, X.key(x), X.key(X.key(x))]) near(X.T(s, y), 0, 1e-7); near((x * x - x + 1) ** 3 / (x * (x - 1)) ** 2, s * s - 3 * s + 9); near(X.sumOf(1 - x), 3 - s); near(X.sumOf(1 / x), 3 - s); }
for (const s of range(-40, 40)) { const r = X.rootsOf(s / 3); ok(r[0] < 0 && r[1] > 0 && r[1] < 1 && r[2] > 1); r.forEach((x, i) => { near(X.T(s / 3, x), 0, 1e-6); near(X.key(x), r[(i + 2) % 3], 1e-6); }); }
for (const s of range(-50, 50)) { ok(X.T(s, 1) === -1 && X.T(s, -1) === 3 - 2 * s); }
near(X.rootsOf(3)[2], 2.8793852, 1e-6);
// buttons: only 1, 2, 3, 4, 6; the examples of the text
const homes = new Set();
for (const a of range(-6, 6)) for (const b of range(-6, 6)) for (const c of range(-6, 6)) for (const d of range(-6, 6)) { const r = X.run([a, b, c, d]); if (!r.dead && r.home) homes.add(r.home); }
same([...homes].sort(), [1, 2, 3, 4, 6]);
for (const [k, n] of [[[0, 1, 1, 0], 2], [[-1, 1, 0, 1], 2], [[-1, 0, 0, 1], 2], [[1, -1, 1, 0], 3], [[1, 1, -1, 1], 4], [[1, 1, -1, 2], 6], [[3, 3, -1, 3], 6], [[1, 1, 1, 0], 0]]) same(X.run(k).home, n);
// the numbers u_n and their polynomials
for (const t of [1, 2, 3, -2, 5]) for (const D of [5, 7, -3, 11]) { const u = [0, 1]; for (let i = 2; i < 7; i++) u.push(t * u[i - 1] - D * u[i - 2]); same([u[2], u[3], u[4], u[5], u[6]], [t, t * t - D, t * (t * t - 2 * D), t ** 4 - 3 * t * t * D + D * D, t * (t * t - D) * (t * t - 3 * D)]); }
// the stars: each number leads to the next
const by = { 2: (x) => -1 / x, 3: X.key, 4: (x) => (1 + x) / (1 - x), 6: (x) => (3 + 3 * x) / (3 - x) };
for (const n of [2, 3, 4, 6]) for (const g of [11, -37, 62, 5]) { const r = X.met(n, g); r.forEach((x, i) => near(by[n](x), r[(i + 1) % n], 1e-6)); }
same(X.met(3, 30).map((x) => (Number.isFinite(x) ? Math.round(x * 1e6) / 1e6 : x)), [1, 0, Infinity]);
// equal sums
{ const f = (x, y, z) => [x + 1 / y, y + 1 / z, z + 1 / x]; same(f(2, -1, 0.5), [1, 1, 1]); const r = [2 * Math.SQRT2, -Math.SQRT1_2, Math.SQRT2 / 3, (3 * Math.SQRT2) / 4]; r.forEach((x, i) => near(x + 1 / r[(i + 1) % 4], Math.SQRT2)); }
for (const n of range(3, 12)) for (const j of range(1, n - 1)) { const g = (a, b) => (b ? g(b, a % b) : a); if (g(j, n) > 1) continue; const k = 2 * Math.cos((Math.PI * j) / n); const r = [0.37]; for (let i = 0; i < n; i++) r.push(1 / (k - r.at(-1))); near(r[n], r[0], 1e-6); for (const i of range(1, n - 1)) ok(Math.abs(r[i] - r[0]) > 1e-6); }
// one button for all: cubic equations with a button
const real = (p, q) => range(0, 2).map((k) => 2 * Math.sqrt(-p / 3) * Math.cos((Math.acos(((3 * q) / (2 * p)) * Math.sqrt(-3 / p)) - 2 * Math.PI * k) / 3));
const rational = (p, q) => range(1, Math.abs(q)).some((d) => q % d === 0 && (d ** 3 + p * d + q === 0 || -(d ** 3) - p * d + q === 0));
const count = (N) => { let all = 0, some = 0; for (const p of range(-N, N)) for (const q of range(-N, N)) { if (!q || rational(p, q)) continue; all++; const D = -4 * p ** 3 - 27 * q * q; if (D > 0 && Number.isInteger(Math.sqrt(D))) { some++; if (N <= 30) { const [a] = real(p, q), e = Math.sqrt(D) / (3 * a * a + p), b = (-a + e) / 2, c = (-a - e) / 2; near(b ** 3 + p * b + q, 0, 1e-6); const z = -b / a, z1 = -c / b; near(z1, 1 - 1 / z, 1e-7); const s = z + z1 - a / c; near(X.T(s, z), 0, 1e-5); } } } return [all, some]; };
count(30);
same(count(100), [39116, 66]);
{ const a = real(-3, 1).sort((x, y) => x - y)[1]; near(a, 0.3472964, 1e-6); const z = 2 / a - a; near(z, 6 - a - 2 * a * a); near(z, 5.4115, 1e-4); near(X.T(6, z), 0, 1e-7); near(X.T(0, a), 0); }
// two names
{ const [x0] = X.rootsOf(1), z = (x) => 2 - x - 2 * x * x; for (const x of X.rootsOf(1)) { near(X.T(-5, z(x)), 0, 1e-6); near(z(X.key(x)), X.key(z(x)), 1e-7); near(X.key(x), x * x - x - 1); near(X.key(X.key(x)), 2 - x * x); } ok(x0 < 0); }
// the guess, the cross-ratio
{ const j = (x) => (x * x - x + 1) ** 3 / (x * (x - 1)) ** 2; for (const x of [3, 2 / 3, -0.5, -2, 1 / 3, 1.5]) near(j(x), 343 / 36); const cr = (A, B, C, D) => ((C - A) * (D - B)) / ((C - B) * (D - A)), P = [0, 1, 3, -2], seen = new Set(); for (const a of range(0, 3)) for (const b of range(0, 3)) for (const c of range(0, 3)) { const d = 6 - a - b - c; if (new Set([a, b, c, d]).size === 4) seen.add(cr(P[a], P[b], P[c], P[d]).toFixed(9)); } same([...seen].sort(), [9 / 4, 5 / 9, -4 / 5, -5 / 4, 4 / 9, 9 / 5].map((x) => x.toFixed(9)).sort()); near(cr(1, 0, 3, -2), 4 / 9); near(cr(0, 3, 1, -2), -5 / 4); }
// primes
same([3, 4, 5, 6, 7, -2, -3, -4, -5, -6].map((n) => X.T(1, n)), [13, 41, 91, 169, 281, -7, -29, -71, -139, -239]);
for (const p of range(2, 700).filter(X.isPrime)) {
  same(X.comes(1, p), p === 7 || [1, 6].includes(p % 7));
  same(X.comes(0, p), p === 3 || [1, 8].includes(p % 9));
  same(X.comes(-1, p), p === 13 || [1, 5, 8, 12].includes(p % 13));
  if (p < 90) for (const s of range(-12, 15)) if (X.bad(s) % p) ok([0, 3].includes(X.solutions(s, p).length));
}
same([1, -1, 5, 7, 10, 11].map(X.bad), [7, 13, 19, 37, 79, 97]);
[1, 2, 3].map((k) => -2 * Math.cos((2 * Math.PI * k) / 7)).forEach((x) => near(X.T(1, x), 0));
for (const u of [1.3, -0.7]) { const t = -(u + 1 / u); near(X.T(1, t), -(u ** 3 + u * u + u + 1 + 1 / u + u ** -2 + u ** -3)); }
// squares in a round
for (const k of range(-10, 6)) { const { t, c, m, f, roots } = X.round3(k); const [a, b, d] = roots; near(d * d + c, a, 1e-6); near(a + b + d, t, 1e-7); near((a + b) * (b + d) * (d + a), 1, 1e-6); near(c, t + 1 - m); for (const x of [0.3, -1.7, 2.2]) { near(f(x * x + c), -f(x) * f(-x), 1e-7); near(f(x), x ** 3 - t * x * x - (t * t + 2 * t + 3) * x + t ** 3 + 2 * t * t + 3 * t + 1); } }
{ const r = [1, 2, 4, 8, 5].map((k) => 2 * Math.cos((2 * Math.PI * k) / 11)); r.forEach((x, i) => near(x * x - 2, r[(i + 1) % 5])); near(r.reduce((a, b) => a + b), -1); }
// the formula, the four presses
{ const s = 1, th = Math.atan((2 * s - 3) / (3 * Math.sqrt(3))) / 3; near((th * 180) / Math.PI, -3.63, 1e-3); [0.445, 1.8019, -1.247].forEach((x) => ok(X.rootsOf(1).some((y) => Math.abs(x - y) < 1e-4))); }
for (const x of [0.3, 2.5, -4]) { const y = (1 + x) / (1 - x), s = x - 1 / x + y - 1 / y; for (const z of [x, y, -1 / x, -1 / y]) near(z ** 4 - s * z ** 3 - 6 * z * z + s * z + 1, 0, 1e-6); near((x - 1 / x) * (y - 1 / y), -4); }
same(range(-3000, 3000).filter((s) => Number.isInteger(Math.sqrt(s * s + 16))), [-3, 0, 3]);
