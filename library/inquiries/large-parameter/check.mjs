// By numbers: what the pieces and the text say.
import assert from "node:assert/strict";
import * as X from "./math.js";
let seed = 11;
const rnd = () => (seed = (seed * 48271) % 2147483647) / 2147483647;
const close = (a, b, e = 1e-9) => assert(Math.abs(a - b) <= e * (1 + Math.abs(b)), `${a} is not ${b}`);
const words = (w) => (assert(typeof w === "string" && !/NaN|undefined|null|Infinity/.test(w), w), assert.equal((w.match(/\$/g) ?? []).length % 2, 0, w), w);
const { PI, E, sqrt, log, exp, sin, cos, tan, abs } = Math, sum = (a) => a.reduce((x, y) => x + y, 0), range = (n) => Array.from({ length: n }, (_, i) => i);
const area = (g, a, b, N = 4000) => { let s = g(a) + g(b); const h = (b - a) / 2 / N; for (let i = 1; i < 2 * N; i++) s += (i % 2 ? 4 : 2) * g(a + i * h); return (s * h) / 3; };

// the last one
assert.equal(range(10).reduce((s, i) => s + BigInt(i + 1) ** 10n, 0n), 14914341925n);
const last = (n, m) => sum(X.terms(n, m));
close(1 / last(10, 10), 0.6705, 1e-4), close(1 / last(100, 100), 0.636, 2e-4), close(1 / last(1000, 1000), 0.6325, 1e-4);
close(1 / (1 - 1 / E), 1.58198, 1e-5), close(1 - 1 / E, 0.63212, 1e-5), close(1 - E ** -3, 0.95, 1e-3);
for (const n of [3, 10, 200]) X.terms(n, n).forEach((t, j) => assert(t <= exp(-j) + 1e-15));
for (const c of [0.2, 0.7, 2]) close(1 / last(20000, 20000 * c), 1 - exp(-c), 1e-3);
assert(1 / last(3000, 2) < 0.002 && 1 / last(200, 40000) > 1 - 1e-12);
const power = (m) => { let a = 0, b = m; for (let i = 0; i < 90; i++) { const c = (a + b) / 2; if (last(m, c) - 1 > 1) a = c; else b = c; } return a; };
for (const m of [3, 4, 5, 10, 100, 1000]) assert(power(m) < m * log(2)), close(power(m), 1.5 * log(2) * ((2 * m) / 3 - 1), 0.02);
close(power(3), 1, 1e-9), close(power(100), 68.27497, 1e-7), close(98.5 * log(2), 68.275, 1e-6), close(100 * log(2), 69.31, 1e-4), close(1.5 * log(2), 1.04, 1e-3);
close(sum(range(80).map((j) => j / 2 ** j)), 2), close(sum(range(80).map((j) => (j * j) / 2 ** j)), 6);
for (const n of [10, 30, 100, 1000]) for (const m of [2, n / 10, n, 5 * n]) for (const k of [1, 5, 10]) words(X.lastWords(n, m, k));

// friends
const same = (r, n) => sum(X.people(n).map((p) => p ** r));
close(same(2, 100), 0.0563, 1e-4), close(same(3, 100), 0.00366, 1e-5), close(same(4, 100), 0.000253, 1e-6);
assert.deepEqual([2, 3, 4].map((r) => Math.round(1 / same(r, 100))), [18, 273, 3960]);
for (const r of [2, 3, 4]) close(same(r, 4000) / ((2 / (PI * 4000)) ** (r / 2) * sqrt((PI * 4000) / 2 / r)), 1, 1e-3);
close((2 / (PI * 100)) * sqrt((PI * 100) / 4), 0.0564, 1e-3), close(2 / (sqrt(3) * PI), 0.37, 0.01), close((4 / PI ** 2) * sqrt(PI / 8), 0.254, 1e-3);
for (const n of [2, 10, 100]) { const p = X.people(n), m = n / 2; for (let j = 0; j <= m; j++) assert(p[m + j] / p[m] <= exp((-j * j) / n) + 1e-12), j && close(p[m + j] / p[m], range(j).reduce((a, i) => (a * (m - i)) / (m + 1 + i), 1)); }
for (const n of [3, 11, 101]) assert(Math.max(...X.people(n)) <= Math.max(...X.people(n - 1)) + 1e-15);
{ let s = 0; const half = (n) => 4 * Math.ceil(sqrt(n)) + 2; for (let n = 1; n <= 10000; n++) { const m = n >> 1; for (let k = Math.max(0, m - half(n)); k <= Math.min(n, m + half(n)); k++) s += X.chance(n, k, 0.5) ** 4; } const rest = 4 / (PI ** 1.5 * sqrt(9999)); close(s, 0.487367, 1e-6), assert(rest < 0.0072 && s + rest < 0.495), close(s / (1 + s), 0.33, 0.01); for (const n of [2, 3, 10, 101, 1000]) assert(same(4, n) <= 2 / (PI * (n - 1)) ** 1.5); }
{ const H = X.wait(3); assert(X.round(H, () => 1) && X.round(H, () => 0)); let i = 0; assert(!X.round(H, () => i++ % 2)); }
words(X.friendWords(0, [[], [], []])), words(X.friendWords(12, [[1, 4], [3], []]));

// money
const P = X.people(100), M = X.money(100), top = (a, k) => sum(a.slice(k));
close(sum(P), 1), close(sum(M), 1), close(1.05 ** 100, 131.5, 1e-3), close(0.9 ** 50, 0.005, 1e-3), close(sqrt(0.9), 0.9487, 1e-4);
P.forEach((p, k) => close((p * 1.5 ** k * 0.6 ** (100 - k)) / 1.05 ** 100, M[k]));
assert(top(P, 62) < 0.0106 && top(P, 62) > 0.0099), close(top(M, 62), 0.984, 1e-3);
{ const A = X.people(1000), B = X.money(1000), a = top(A, 621), b = 1 - top(B, 621); assert(a > 0.9e-14 && a < 1e-14 && sum(B.slice(0, 621)) < 1e-10 && b < 1e-6), close(1.05 ** 1000 / 1e21, 1.5, 0.05); }
{ const I = log(2) + (5 / 7) * log(5 / 7) + (2 / 7) * log(2 / 7); close(I, 0.095, 1e-3), close(1 / X.chance(1000, 714, 0.5) / 1e42, 4.42, 1e-3); }
assert(8e9 * top(X.people(1000), 621) < 8e-5), close(top(P, 62), 0.01049, 1e-3), close(X.chance(100, 60, 0.6), 0.0812, 1e-3), close(sum(range(21).map((i) => X.chance(100, 50 + i, 0.6))), 0.9685, 1e-4), close(sqrt(1.0125), 1.00623, 1e-5);
{ const g = (x) => (1 + x / 2) * (1 - 0.4 * x); close(g(0.25), 1.0125), assert(range(101).every((i) => g(i / 100) <= g(0.25)) && g(0.5) <= 1 && g(0.51) < 1), close(sqrt(1.0125), 1.006, 1e-3); }
close((sqrt(1.5) + sqrt(0.6)) / 2, 0.99967, 1e-5), close(((sqrt(1.5) + sqrt(0.6)) / 2) ** 1000, 0.72, 1e-3), close(sqrt(1.5) / (sqrt(1.5) + sqrt(0.6)), 0.6126, 1e-4);
for (const n of [10, 100, 1000]) for (const s of [0, 1, 37, 50, 62, 71, 99, 100]) words(X.moneyWords(n, Math.round((n * s) / 100)));
assert(!/100\.00/.test([X.moneyWords(100, 30), X.lastWords(1000, 5000, 10)].join()));

// light in the shadow
for (const d of [0, 0.7, 1, 2.3, 9]) close(X.far(X.chain(d)), 1, 0.03), words(X.spotWords(d));
for (const n of [1, 2, 3, 6, 10]) close(X.far(X.chain(0, { covered: true, to: 2 * n - 1, fade: 0 })), 2 * n, 1e-3), words(X.ringWords(n));
close(X.far(X.chain(0, { to: 1, fade: 0 })), 2, 1e-3), assert(X.far(X.chain(0, { to: 2, fade: 0 })) < 1e-2);
[1, 2, 3].forEach((n, i) => close(sqrt(n * 0.0005 * 1000), [0.71, 1, 1.22][i], 5e-3));
{ // the law, for one function, and the mirror
  const g = (t) => 1 + t * t, f = (t) => t + t * t / 3, df = (t) => 1 + (2 * t) / 3;
  for (const l of [200, 400]) { const re = area((t) => g(t) * cos(l * f(t)), 0, 1, 20000), ends = (g(1) / df(1)) * sin(l * f(1)) / l - (g(0) / df(0)) * sin(0) / l; assert(abs(re - ends) < 3 / l ** 2); }
  const way = (x) => sqrt(1 + x * x) + sqrt(1 + (3 - x) ** 2); for (const x of range(100)) assert(way(x / 10 - 3) >= way(1.5) - 1e-12);
}
// the square plate: the mean over the directions against the formula
for (const A of [300, 1000]) { const c = (8 / 2 / PI) * area((t) => cos(A / cos(t) ** 2), 0, PI / 4, 20000), s = (8 / 2 / PI) * area((t) => sin(A / cos(t) ** 2), 0, PI / 4, 20000); close(Math.hypot(c, s), (4 / 2 / PI) * sqrt(PI / A), 0.012); }

// the duck
close((X.EDGE * 180) / PI, 19.47, 1e-3), close((Math.atan(1 / sqrt(2)) * 180) / PI, 35.3, 1e-3), close(tan(X.EDGE), 1 / sqrt(8));
for (const b of [0.01, 0.1, 0.25, 0.33]) { const w = X.waves(b); assert.equal(w.length, 2); for (const th of w) { const u = tan(th), D = 5; close(u / (1 + 2 * u * u), tan(b), 1e-9); const x = D - (D / 2) * cos(th) ** 2, y = (D / 2) * cos(th) * sin(th); close(y / x, tan(b)), close(Math.hypot(x - 0.75 * D, y), D / 4); } }
assert.equal(X.waves(X.EDGE).length, 1), assert.equal(X.waves(0.35).length, 0), assert.equal(X.waves(2).length, 0);
for (const [a, b] of X.crest(3)) assert(abs(Math.atan2(b, a)) <= X.EDGE + 1e-9);
// a crest is at a right angle to its wave
{ const c = X.crest(1), i = 90, th = ((i - 60) / 60) * 1.45, dx = c[i + 1][0] - c[i - 1][0], dy = c[i + 1][1] - c[i - 1][1]; close((dx * cos(th) - dy * sin(th)) / Math.hypot(dx, dy), 0, 4e-3); }
for (const V of [0.5, 1, 4]) for (const b of [0, 0.1, X.EDGE, 0.5, 2.5]) words(X.duckWords(b, V));
close(1000 ** -0.5, 0.03, 0.01), close(1000 ** (-1 / 3), 0.1), close(1000 ** (1 / 6), 3, 0.06);

// the planet
for (const [k, o] of Object.entries(X.openings)) { const all = area(o.f, -1, 1); for (const l of [1, 7.3, 40]) close(o.F(l), area((x) => o.f(x) * cos(l * x), -1, 1) / all, 1e-6); for (const l of [5, 60, 350, 700]) words(X.planetWords(k, l)); for (let l = 5; l < 700; l += 0.37) assert(o.F(l) ** 2 <= X.light(k)[Math.floor(l)] * 1.01 + 1e-20, `${k} ${l}`); }
assert.equal(X.from("clear"), null), assert.equal(X.from("bell"), 24), assert(X.from("smooth") === 94 && X.from("square") === 112 && X.from("corner") === 632), close(X.openings.bell.f(1), 4e-6, 1e-6), close((1 / 1e5) ** 2, 1e-10, 1e-20);
for (const [k, a] of [["corner", 4], ["square", 16]]) for (let l = 60; l < 700; l += 0.9) assert(abs(X.openings[k].F(l)) <= a / l ** (k === "corner" ? 2 : 3));
{ const F = X.openings, d = 6e-7; // the bounds of try best
  for (let l = 24.2; l < 700; l += 0.13) assert(abs(F.bell.F(l)) <= (exp((-l * l) / 50) + d) / (1 - d) && abs(F.square.F(l)) <= (15 * (l * l + 3 * l + 3)) / l ** 5 && abs(F.corner.F(l)) <= 4 / l ** 2);
  assert((0.4 * exp(-12.5)) / sqrt(2 * PI) < d && area((x) => exp((-x * x) / 2), 5, 14) * 2 / sqrt(2 * PI) < d && (exp(-(24.2 ** 2) / 50) + d) / (1 - d) < 1e-5 && (15 * (120 ** 2 + 363)) / 120 ** 5 < 1e-5 && 4 / 633 ** 2 < 1e-5); }
for (let m = 1; m < 400; m++) { const p = X.chance(2 * m, m, 0.5); assert(m * p * p < 1 / PI); }
for (const [n, w] of [[2, 1.12], [100, 1.02]]) { const f = (r) => (n - 1) * log(r) - (r * r) / 2, t = sqrt(n - 1); let a = t, b = t + 3; for (let i = 0; i < 60; i++) { const c = (a + b) / 2; if (f(t) - f(c) < 1) a = c; else b = c; } close(a - t, w, 3e-3); }
close(area(X.openings.smooth.f, -1, 1) / E, 0.444, 1e-3), assert(area(X.openings.smooth.f, -1, 1) / E > exp(-4 / 3) && (2 * exp(1 / 3)) / 3e5 < 1e-5);
for (let l = 1; l < 700; l += 0.7) assert(abs(X.openings.smooth.F(l)) <= (2 * exp(1 / 3)) / l);
// the border of the wake against a direction inside, for a smooth strength
{ const w = (u) => (abs(u - 0.7) < 0.5 ? exp(-1 / (1 - ((u - 0.7) / 0.5) ** 2)) : 0), size = (r, l) => { const f = (u) => l * (1 - r * u) * sqrt(1 + u * u); return Math.hypot(area((u) => w(u) * cos(f(u)), 0.2, 1.2, 40000), area((u) => w(u) * sin(f(u)), 0.2, 1.2, 40000)); }, r = 1 / sqrt(8); close((size(r, 64000) * 40) / (size(r, 8000) * 20), 1, 0.05); for (const l of [1000, 8000, 64000]) assert(size(0.33, l) * sqrt(l) < 4); }
// a very short wave is not told as 0
assert.match(words(X.duckWords(0.0052, 0.5)), /less than \$0\.05\$ centimetres/);
// the short wave of the duck: which one is missing on real water
close(X.SLOWEST, 0.2313, 1e-3), assert(/missing/.test(X.duckWords((11 * PI) / 180, 0.5)) && !/missing/.test(X.duckWords((19 * PI) / 180, 0.5)) && !/missing/.test(X.duckWords((11 * PI) / 180, 4)));
// the angle at a place, from the wave number and the way
for (const [x, y, th] of [[5, 1, 0.3], [3, 1, 1.1], [2, 0.4, -0.7]]) { const u = tan(th); close((-x * cos(th) + y * sin(th)) / cos(th) ** 2, -(x - y * u) * sqrt(1 + u * u)); }
// the double standstill of the wake
for (const [x, y] of [[3, 1], [sqrt(8), 1], [2, 1]]) for (const u of [-1, 0.2, 0.7, 2]) { const p = (v) => (x - y * v) * sqrt(1 + v * v), e = 1e-5; close((p(u + e) - p(u - e)) / 2 / e, (x * u - y * (1 + 2 * u * u)) / sqrt(1 + u * u), 1e-7); }

// nobody at the top
for (const n of [1, 2, 3, 10, 100, 1000]) { const s = sqrt(n); close(area((r) => X.weight(n, r), 0, s + 9, 9000), 1, 1e-4); if (n > 1) { const t = sqrt(n - 1); for (const d of [-0.3, 0.3]) if (t + d > 0) assert(X.weight(n, t + d) < X.weight(n, t)); } words(X.shellWords(n, [])), words(X.shellWords(n, [s, s + 1])); }
{ const n = 100, all = range(1500).map(() => X.distance(n, rnd)); assert(all.filter((r) => abs(r - 10) < 4.3).length / 1500 > 8 / 9), close(sum(all) / 1500, 10, 0.02), close(sum(all.map((r) => (r * r - n) ** 2)) / 1500, 2 * n, 0.15); }
close(0.6 ** 100 / 1e-23, 6.5, 0.01), close((2 / 3) ** 40, 1e-7, 1e-7), close(exp(range(40).reduce((a, i) => a + log((100 - i) / (i + 1)), 0)) / 1e28, 1.37, 0.01);
[[1e6, 0.032, 0.27], [1e12, 0.001, 0.19]].forEach(([l, a, b]) => (close(l ** -0.25, a, 1e-3), close(1 / sqrt(log(l)), b, 2e-3)));
// the cube
const slice = (n) => (sqrt(n) / PI) * 2 * area((u) => (u ? sin(u) / u : 1) ** n, 0, n < 4 ? 400 : 40, 40000);
close(slice(2), sqrt(2), 2e-3), close(slice(3), 1.299, 1e-4), close((3 * sqrt(3)) / 4, 1.299, 1e-4), close(slice(300), sqrt(6 / PI), 1e-3), close(sqrt(6 / PI), 1.38197, 1e-5);
for (let u = 0.01; u <= PI; u += 0.01) assert(sin(u) / u <= exp((-u * u) / 6) + 1e-15);
close((2 * 209) / 670, 0.624, 1e-4);
