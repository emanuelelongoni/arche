// By numbers: what the pieces and the text say.
import assert from "node:assert/strict";
import * as X from "./math.js";
const same = assert.deepEqual, near = (a, b, e = 1e-9) => assert(Math.abs(a - b) < e, `${a} ${b}`);
const gcd = (a, b) => (b ? gcd(b, a % b) : a < 0n ? -a : a), low = ([a, b]) => { const g = gcd(a, b) * (b < 0n ? -1n : 1n); return [a / g, b / g]; }, add = ([a, b], [c, d]) => low([a * d + c * b, b * d]);
const big = (l) => l.reduce((t, [a, b]) => add(t, [BigInt(a), BigInt(b)]), [0n, 1n]), prime = (n) => { for (let d = 2; d * d <= n; d++) if (n % d === 0) return false; return n > 1; };
const primes = Array.from({ length: 400 }, (_, n) => n).filter(prime);

// five pieces: the areas by the corners, and the best difference
for (const [e, f, k] of [[0.3, 0.7, 0.2], [0.5, 0.5, 0.5]]) { const M = [k, 1 + k * (f - 1)], t = (P, Q, R) => Math.abs((Q[0] - P[0]) * (R[1] - P[1]) - (R[0] - P[0]) * (Q[1] - P[1])) / 2, D = [0, 1], E = [e, 0], F = [1, f]; [t([0, 0], E, D), t(E, [1, 0], F), t(F, [1, 1], D), t(E, M, D), t(E, F, M)].forEach((v, i) => near(v, X.five(e, f, k)[i])); }
const delta = (5 * Math.sqrt(5) - 11) / 8, alpha = (3 - Math.sqrt(5)) / 4;
near(X.range(X.five(2 * alpha, 1 - 2 * alpha, 0.5)), delta), near(0.25 - alpha ** 2 - alpha, delta), near(alpha, (1 - 2 * alpha) ** 2 / 2);
let least = 1; for (let e = 1; e < 200; e++) for (let f = 1; f < 200; f++) for (let k = 90; k <= 110; k += 5) least = Math.min(least, X.range(X.five(e / 200, f / 200, k / 200))); assert(least >= delta && least < delta + 0.002);
{ const g = 2 / 3 - alpha, h = (x) => -0.25 + 2 * x - 3 * x * x; near(h(g), delta), near(h(alpha), delta), assert(g - (1 - 2 * g) ** 2 / 2 > 0.4); }

// twos: the three rules for all small fractions
const some = []; for (let a = -24; a <= 24; a++) for (const b of [1, 2, 3, 4, 6, 8]) some.push([a, b]);
for (const x of some) for (const y of some) for (const p of [2, 3]) { const s = X.times(X.plus(x, y), p), u = X.times(x, p), v = X.times(y, p); assert(s >= Math.min(u, v)); if (u !== v) assert.equal(s, Math.min(u, v)); assert.equal(X.times([x[0] * y[0], x[1] * y[1]], p), u + v); }
assert.equal(X.tex(X.sum(Array(12).fill(1))), "\\frac{86021}{27720}");
// signed sums of 1, 1/2, ..., 1/n are never whole up to 12, and the terms that occur in whole sums
{ const L = 27720, used = new Set(), s = Array(12).fill(0); let whole = 0; const go = (i, t) => { if (i === 12) { if (t % L === 0) { s.forEach((v, j) => v && used.add(j + 1)); if (s.every(Boolean)) whole++; } return; } for (const v of [0, 1, -1]) { s[i] = v; go(i + 1, t + (v * L) / (i + 1)); } s[i] = 0; }; go(0, 0); same([...used].sort((a, b) => a - b), [1, 2, 3, 4, 6, 12]); assert.equal(whole, 0); }
for (let m = 1; m <= 40; m++) { let t = [1n, BigInt(m)]; for (let n = m + 1; n <= 80; n++) { t = add(t, [1n, BigInt(n)]); assert(t[1] !== 1n); } }
same(big([3, 5, 7, 9, 11, 15, 35, 45, 231].map((n) => [1, n])), [1n, 1n]);
{ let t = [1n, 1n]; for (let n = 2; n <= 150; n++) { t = add(t, [1n, BigInt(2 * n - 1)]); assert(t[1] !== 1n); } }

// one part for each prime, for sixtieths; and both goals of the dial
const seen = new Set(); for (let n = 0; n < 60; n++) { const p = X.parts60(n), t = p.reduce(X.plus, [0, 1]); assert.equal(X.plus(t, [-n, 60])[1], 1); seen.add(String(p)); } assert.equal(seen.size, 60);
same(X.parts60(47), [[1, 4], [1, 3], [1, 5]]), same(X.parts60(18), [[2, 4], [0, 3], [4, 5]]);
// averages of powers
for (let k = 2; k <= 14; k += 2) { let s = 0n; for (let N = 1; N <= 90; N++) { s += BigInt(N) ** BigInt(k); const extra = primes.filter((p) => N % p === 0 && k % (p - 1) === 0); assert.equal(big([...extra.map((p) => [1, p])]).length, 2); assert.equal(add(low([s, BigInt(N)]), big(extra.map((p) => [1, p])))[1], 1n); assert.equal(s % BigInt(N) === 0n, extra.length === 0); } }
// denominators of Bernoulli numbers
{ const B = [[1n, 1n]]; const bin = (n, k) => { let r = 1n; for (let i = 0; i < k; i++) r = (r * BigInt(n - i)) / BigInt(i + 1); return r; }; for (let n = 2; n <= 101; n++) { let t = [0n, 1n]; for (let k = 0; k < n - 1; k++) t = add(t, [bin(n, k) * B[k][0], B[k][1]]); B.push(low([-t[0], t[1] * BigInt(n)])); } same([B[2], B[4], B[6]], [[1n, 6n], [-1n, 30n], [1n, 42n]]); assert.equal(B[10][1], 66n); assert.equal(B[100][1], 33330n); }

// colours: all triangles of a net; no line with three colours; areas
for (const d of [2, 3, 4, 6]) { const P = []; for (let x = 0; x <= d; x++) for (let y = 0; y <= d; y++) P.push([X.low([x, d]), X.low([y, d])]); for (const A of P) for (const B of P) for (const C of P) if (X.colour(A) === 0 && X.colour(B) === 1 && X.colour(C) === 2) { const a = X.area([A, B, C]); assert(a[0] !== 0 && a[1] % 2 === 0); } }
same([[0, 0], [1, 0], [1, 1], [0, 1]].map((P) => X.colour(P.map((v) => [v, 1]))), [0, 1, 1, 2]);
// the cut into six: always an odd number, the areas make 1, three can be reached by moving one corner at a time
{ const states = [], R = [1, 2, 3, 4, 5]; for (const a of R) for (const b of R) for (const c of R) for (const d of R) if (X.allowed([a, b], [c, d])) states.push([a, b, c, d]); const count = (s) => X.cut(s.slice(0, 2), s.slice(2)).filter(X.rainbow).length; assert(X.allowed([2, 3], [5, 2])); same([...new Set(states.map(count))].sort(), [1, 3]); for (const s of states) same(X.cut(s.slice(0, 2), s.slice(2)).map((t) => t.area).reduce(X.plus), [1, 1]); const reach = new Set(["2,3,5,2"]), todo = [[2, 3, 5, 2]]; while (todo.length) { const s = todo.pop(); for (const t of states) if (!reach.has(String(t)) && (String(s.slice(0, 2)) === String(t.slice(0, 2)) || String(s.slice(2)) === String(t.slice(2)))) { reach.add(String(t)); todo.push(t); } } assert.equal(reach.size, states.length); }

// series: the coefficients, and the numbers 4 and 9
for (const [key, f, x] of [["sqrt", Math.sqrt(1.1), 0.1], ["cube", Math.cbrt(1.1), 0.1], ["geo", 6 / 5.9, 0.1], ["exp", Math.exp(0.1), 0.1], ["ln", -Math.log(0.9), 0.1]]) near(X.SERIES[key][1].reduce((s, [a, b], n) => s + (a / b) * x ** n, 0), f, 1e-12);
const binomial = (p, q, N) => { const l = [[1n, 1n]]; for (let n = 1; n <= N; n++) l.push(low([l[n - 1][0] * BigInt(p - (n - 1) * q), l[n - 1][1] * BigInt(q * n)])); return l; };
binomial(1, 2, 60).forEach(([, b], n) => assert.equal(4n ** BigInt(n) % b, 0n)), binomial(1, 3, 60).forEach(([, b], n) => assert.equal(9n ** BigInt(n) % b, 0n));

// Wolstenholme; the numbers n with 3 in the numerator
for (const p of primes.filter((p) => p >= 5 && p < 120)) assert.equal(big(Array.from({ length: p - 1 }, (_, i) => [1, i + 1]))[0] % BigInt(p * p), 0n);
{ const l = []; let t = [0n, 1n]; for (let n = 1; n <= 400; n++) { t = add(t, [1n, BigInt(n)]); if (t[0] % 3n === 0n) l.push(n); } same(l, [2, 7, 22]); }
console.log("local: all right");
