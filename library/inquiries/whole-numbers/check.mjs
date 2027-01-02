// The mathematics of the text and of the pieces. Run by docs/proposals/inquiries/workshop/check.mjs.
import assert from "node:assert/strict";
import * as X from "./math.js";
const ok = (x, why) => assert.ok(x, why), same = (a, b) => assert.deepEqual(a, b), near = (a, b, e = 1e-7) => ok(Math.abs(a - b) < e, `${a} ${b}`);
const range = (a, b) => Array.from({ length: b - a + 1 }, (_, i) => a + i), prime = (n) => n > 1 && range(2, Math.floor(Math.sqrt(n))).every((d) => n % d);
const PHI = X.PHI;

// powers
same(X.sums([-4, 1], 6), [2, 4, 14, 52, 194, 724, 2702]); same(X.sums([-1, -1], 6), [2, 1, 3, 4, 7, 11, 18]); same(X.sums([0, -1, -1], 10), [3, 0, 2, 3, 2, 5, 5, 7, 10, 12, 17]);
for (const [n, v] of [[2, 13.9282], [3, 51.98076], [4, 193.99485], [5, 723.99862], [6, 2701.99963], [10, 524173.999998]]) { const { near: k, rest } = X.power([2, 1, 3, 1], n); near(Number(k) + rest, v, 1e-5); }
for (const n of range(1, 20)) { const s = X.sums([-4, 1], n)[n], p = X.power([2, 1, 3, 1], n); same(Number(p.near), s); ok(p.rest < 0 && s % 2 === 0); ok(X.power([1, 1, 2, 1], n).rest * (n % 2 ? 1 : -1) > 0); }
near((1.5) ** 10, 57.665, 1e-3); ok(5 - 2 * Math.sqrt(6) > 0.101 && 100 * Math.log10(5 - 2 * Math.sqrt(6)) < -99 && 100 * Math.log10(5 - 2 * Math.sqrt(6)) > -100); near(100 * Math.log10(5 - 2 * Math.sqrt(6)), -99.559, 1e-3);
{ const a = (1 + Math.sqrt(3)) / 2, b = 1 - a; near(a * a + b * b, 2); near(a ** 3 + b ** 3, 2.5); }
// sums modulo primes, and the first number that is no prime and passes
for (const c of [[-4, 1], [-1, -1], [0, -1, -1], [2, -3, 5], [1, 0, -2, 1]]) for (const p of [2, 3, 5, 7, 11, 13]) { const s = X.sums(c, p); ok((s[p] - s[1]) % p === 0); }
{ const mul = (A, B, n) => A.map((r) => [0, 1, 2].map((j) => (r[0] * B[0][j] + r[1] * B[1][j] + r[2] * B[2][j]) % n)), s = (n) => { let R = [[1, 0, 0], [0, 1, 0], [0, 0, 1]], M = [[0, 1, 0], [0, 0, 1], [1, 1, 0]], e = n; while (e) { if (e & 1) R = mul(R, M, n); M = mul(M, M, n); e >>= 1; } return (3 * R[0][0] + 2 * R[0][2]) % n; };
  const N = 271441, sieve = new Uint8Array(N + 1).fill(1); for (let i = 2; i * i <= N; i++) if (sieve[i]) for (let j = i * i; j <= N; j += i) sieve[j] = 0;
  let first = 0; for (let n = 2; n <= N && !first; n++) if (!sieve[n] && s(n) === 0) first = n; same(first, 271441); same(521 * 521, N); }
{ const [r, b] = X.solutions([0, -1, -1]); near(r[0], 1.3247, 1e-4); near(Math.hypot(...b), 1 / Math.sqrt(r[0])); }
// small and large
{ let [a, b] = [1, 0]; for (let i = 0; i < 10; i++) [a, b] = [a + 2 * b, a + b]; same([a, b], [3363, 2378]); ok(1 / (a + b * Math.SQRT2) < 1 / 6000); }
for (const a of range(-60, 60)) for (const b of range(-60, 60)) if (a || b) ok(Math.abs(a + b * Math.SQRT2) * (Math.abs(a) + Math.abs(b) * Math.SQRT2) >= 1 - 1e-9);
// Kronecker in small degrees: all equations whose solutions lie in the closed disc consist of roots of unity
for (const c of [...range(-2, 2).flatMap((a) => range(-1, 1).map((b) => [a, b])), ...range(-3, 3).flatMap((a) => range(-3, 3).flatMap((b) => [-1, 1].map((d) => [a, b, d])))]) { const z = X.solutions(c); if (c.at(-1) && z.every((w) => Math.hypot(...w) <= 1 + 1e-4)) for (const w of z) ok(range(1, 12).some((k) => { const [x, y] = X.cpow(w, k); return Math.hypot(x - 1, y) < 1e-2; }), `${c}`); }
// on the rim
{ const z = X.solutions([-1, -1, -1, 1]); near(z[0][0], 1.72208, 1e-4); same(z.filter((w) => Math.abs(Math.hypot(...w) - 1) < 1e-8).length, 2); const s = X.sums([-1, -1, -1, 1], 60), d = range(1, 50).map((n) => Math.abs(s[n] - 2 - z[0][0] ** n)); ok(Math.min(...d) < 0.02); }
// three halves
{ let big = 0; for (const n of range(1, 20)) if (Math.abs(X.power([3, 0, 2, 2], n).rest) >= 0.2) big++; ok(big >= 8); }
// the three steps for a concrete number: x³ = x + 1
{ const c = [0, -1, -1], g = range(0, 40).map((n) => (n < 12 ? 0 : X.sums(c, n)[n])), z = X.solutions(c); for (const [re, im] of z) { const q = [[re * re - im * im - 1, 2 * re * im], [re, im], [1, 0]], d = [3 * (re * re - im * im) - 1, 6 * re * im]; for (const n of [12, 15]) { const u = [0, 1].map((k) => q.reduce((s, b, j) => s + b[k] * g[n + j], 0)), p = X.cpow([re, im], n); near(u[0], p[0] * d[0] - p[1] * d[1], 1e-5); near(u[1], p[0] * d[1] + p[1] * d[0], 1e-5); } } }
// the golden base
same([1, 2, 3, 4, 5].map(X.written), ["1", "10.01", "100.01", "101.01", "1000.1001"]);
for (const N of range(1, 400)) { const { list, done } = X.greedy(N); ok(done, `${N}`); near(list.reduce((s, k) => s + PHI ** k, 0), N, 1e-6); ok(list.every((k, i) => !i || list[i - 1] - k >= 2)); if (N <= 50) ok(list[0] <= 8 && list.at(-1) >= -8); }
{ const in_ = []; for (const a of range(-20, 20)) for (const b of range(-20, 20)) { const x = a + b * PHI, y = a + b * (1 - PHI); if (x >= 0 && x < 1 && y >= -PHI - 1e-9 && y <= 1 + 1e-9) in_.push([a, b]); } same(in_, [[-1, 1], [0, 0]]); }
near(PHI ** 3 / 2 - PHI, 0.5); near(PHI ** -2 / (1 - PHI ** -3), 0.5);
// rooms: the list of families is complete in degrees up to three (a fresh search), and all lie where they should
for (const c of X.FAMILIES) ok(X.solutions(c).every((z) => z[1] === 0) && X.realRoots(c).at(-1) - X.realRoots(c)[0] <= 4 + 1e-6);
{ const has = new Set(X.FAMILIES.map(String)), fits = (r) => r.every((z) => z[1] === 0) && r.at(-1)[0] >= -2.5 - 1e-9 && r[0][0] <= 2.5 + 1e-9 && r[0][0] - r.at(-1)[0] <= 4 + 1e-9, whole = (c) => range(-3, 3).some((x) => c.reduce((s, v) => s * x + v, 1) === 0);
  for (const a of range(-5, 5)) for (const b of range(-7, 7)) { const c = [a, b]; if (a * a - 4 * b > 0 && !whole(c) && fits(X.solutions(c))) ok(has.has(`${c}`), `${c}`); }
  for (const a of range(-7, 7)) for (const b of range(-7, 19)) for (const d of range(-16, 16)) { if (a * a * b * b - 4 * b ** 3 - 4 * a ** 3 * d - 27 * d * d + 18 * a * b * d <= 0) continue; const c = [a, b, d]; if (!whole(c) && fits(X.solutions(c))) ok(has.has(`${c}`), `${c}`); } }
for (const a of range(-25, -15)) for (const L of range(10, 40)) ok(X.inRoom(a / 10, L / 10).length <= 18); same(X.inRoom(-2, 4).length, 18); same(X.inRoom(0, 1).map((r) => r.map(Math.round)), [[0], [1]]);
// in [-2, 2] every family consists of numbers 2 cos(360° r)
for (const r of X.inRoom(-2, 4)) for (const x of r) ok(range(1, 40).some((k) => { const t = (Math.acos(Math.max(-1, Math.min(1, x / 2))) * k) / (2 * Math.PI); return Math.abs(t - Math.round(t)) < 1e-4; }));
// C_k, and the averages
{ const C = [[2], [1, 0], [1, 0, -2]], at = (c, x) => c.reduce((s, v) => s * x + v, 0); for (let k = 2; k < 8; k++) { const a = [...C[k], 0], b = [0, 0, ...C[k - 1]]; C.push(a.map((v, i) => v - b[i])); } for (const k of range(1, 8)) for (const t of [0.3, 1.1, 2.9]) near(at(C[k], 2 * Math.cos(t)), 2 * Math.cos(k * t)); ok(C.slice(1).every((c) => c[0] === 1)); }
for (const p of [3, 5, 7, 11, 13, 101]) { const l = range(1, (p - 1) / 2).map((k) => 4 * Math.cos((Math.PI * k) / p) ** 2); near(l.reduce((a, b) => a + b) / l.length, 2 - 2 / (p - 1)); }
// numbers that stay near, and Mahler's game
{ const d = 0.25; let m = 7; ok(2 * d * (m - d) >= 3); let u = m - d, v = m + d; for (let n = 1; n < 12; n++) { const a = u ** (n + 1), b = v ** (n + 1); ok(b - a >= 3); const k = Math.ceil(a + d); ok(k + 1 + d <= b + 1e-9); u = (k - d) ** (1 / (n + 1)); v = (k + d) ** (1 / (n + 1)); } for (const n of range(1, 10)) ok(Math.abs(u ** n - Math.round(u ** n)) <= d + 1e-3); }
same(X.game(1n).map(Number), [1, 2, 3, 5]); for (let k = 1n; k <= 20000n; k++) ok(X.game(k).length < 200);
// problems
for (const n of range(1, 15)) { const s = X.sums([-6, 4], n)[n]; ok(s % 2 ** n === 0); } near((1 - PHI) * (1 + Math.SQRT2), -1.492, 1e-3); near(3 - Math.sqrt(7), 0.354, 1e-3); near(3 - Math.sqrt(5), 0.7639, 1e-4);
{ const c = [1, 0, -1, -1, -1, -1, -1, 0, 1, 1], M = X.solutions(c).map((z) => Math.hypot(...z)).filter((r) => r > 1 + 1e-6).reduce((a, b) => a * b, 1); near(M, 1.17628, 1e-5); same(X.solutions(c).map((z) => Math.hypot(...z)).filter((r) => Math.abs(r - 1) < 1e-6).length, 8); }
