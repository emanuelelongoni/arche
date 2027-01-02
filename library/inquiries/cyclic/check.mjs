// By numbers: what the pieces and the text say.
import assert from "node:assert/strict";
import * as X from "./math.js";
const eq = assert.deepEqual, upto = (n) => [...Array(n).keys()], from = (a, b) => upto(b - a + 1).map((x) => x + a), sorted = (l) => [...l].sort((a, b) => a - b);
const { gcd, mod } = X, P = from(2, 800).filter((n) => from(2, Math.floor(Math.sqrt(n))).every((d) => n % d));
// wheels
for (const m of from(2, 12)) for (const n of from(2, 12)) {
  const s = X.settings(m, n), d = gcd(m, n);
  eq(s.length, (m * n) / d), assert(s.every(([a, b]) => mod(a - b, d) === 0));
}
let share = 1, primes = 0; for (const p of P) (share *= 1 - 1 / p), primes++;
assert(share < 0.1 && share > 0.05);
// even choices
eq(X.even(7, 12), [0, 2, 4, 6, 7, 9, 11]), eq(X.gaps([0, 2, 4, 5, 7, 9, 11], 12), [2, 2, 1, 2, 2, 2, 1]), eq(X.even(3, 8), [0, 3, 6]);
for (const n of from(3, 40)) for (const k of from(1, n - 1)) if (gcd(k, n) === 1) {
  const t = from(1, n - 1).find((x) => (k * x) % n === 1), e = X.even(k, n);
  eq(sorted(X.row(k, t, n)), e);
  const moved = e.map((x) => (x + t) % n); eq(e.filter((x) => !moved.includes(x)), [0]), eq(moved.filter((x) => !e.includes(x)), [1]);
  for (const j of from(1, k - 1)) { const d = new Set(e.map((x, i) => (i + j < k ? e[i + j] - x : e[i + j - k] + n - x))); eq(sorted(d), [Math.floor((j * n) / k), Math.ceil((j * n) / k)]); }
}
eq(sorted(X.row(7, 11, 19)), [0, 3, 6, 9, 11, 14, 17]), eq(X.gaps(X.row(7, 11, 19), 19), [3, 3, 3, 2, 3, 3, 2]), eq(sorted(X.row(7, 18, 31)), [0, 5, 10, 15, 18, 23, 28]), eq(X.gaps(X.row(7, 18, 31), 31), [5, 5, 5, 3, 5, 5, 3]);
eq([Math.round(19 * Math.log2(1.5)), Math.round(31 * Math.log2(1.5))], [11, 18]);
// halves of a ring, and two sets of four tones
for (const k of from(1, 6)) for (const m of upto(4 ** k)) { const n = 2 * k, a = upto(n).map((i) => (m >> i) & 1); if (a.reduce((x, y) => x + y) !== k) continue; for (const r of upto(n)) eq(upto(n).filter((i) => a[i] && a[(i + r) % n]).length, upto(n).filter((i) => !a[i] && !a[(i + r) % n]).length); }
{
  const A = [0, 1, 4, 6], B = [0, 1, 3, 7], D = (s) => sorted(s.flatMap((a) => s.flatMap((b) => (a === b ? [] : [mod(a - b, 12)])))), hits = (u) => upto(12).filter((c) => String(sorted(A.map((x) => mod(u * x + c, 12)))) === String(B));
  eq(D(A), D(B)), eq([hits(1), hits(-1)], [[], []]), eq(hits(5), [7]), eq([X.gaps(A, 12), X.gaps(B, 12), X.gaps(A.map((x) => (5 * x) % 12), 12)], [[1, 3, 2, 6], [1, 2, 4, 5], [5, 1, 2, 4]]);
}
// the ruler
eq(X.powers(2, 13), [1, 2, 4, 8, 3, 6, 12, 11, 9, 5, 10, 7]), eq(from(1, 12).filter((g) => X.powers(g, 13).length === 12), [2, 6, 7, 11]), eq(X.powers(2, 17).length, 8);
for (const [p, g] of Object.entries(X.ROOT)) { const r = X.powers(g, +p), n = r.length; eq(n, p - 1); for (const s of upto(n)) for (const t of upto(n)) eq(r[(s + t) % n], (r[s] * r[t]) % p); }
eq(from(1, 12).filter((x) => x ** 3 % 13 === 5), [7, 8, 11]), eq(from(1, 12).filter((x) => x ** 3 % 13 === 2), []), eq(from(1, 12).filter((x) => x ** 5 % 13 === 2), [6]), eq(598 * 13 + 2, 6 ** 5);
for (const n of from(1, 40)) for (const d of from(1, 40)) eq(upto(n).filter((y) => (d * y) % n === 0).length, gcd(d, n));
for (const a of from(3, 20)) for (const b of from(3, 20)) if (gcd(a, b) === 1) assert(upto(a * b).filter((x) => (x * x) % (a * b) === 1).length >= 4);
// arrows
const arrows = (t) => { const s = new Set(); let n = 0; t.forEach((y, i) => t.forEach((z, j) => i !== j && (s.add([j - i, z - y].join()), n++))); return s.size === n; };
for (const p of P.filter((q) => q < 60)) for (const g of from(1, p - 1)) { const r = X.powers(g, p); if (r.length === p - 1) assert(arrows(r)), assert(arrows([...r.slice(1), 1])); }
eq(X.TONES.powers, [...X.powers(2, 11).slice(1), 1]);
for (const p of [5, 11, 13, 19, 29]) { const r = X.powers(2, p); eq(sorted(r.slice(1)), from(2, p - 1)), eq(sorted(r.slice(2)), from(3, p - 1)); }
eq(X.meet(X.TONES.up, 1, 1), 9); for (const x of from(-9, 9)) for (const y of from(-9, 9)) if (x || y) assert(X.meet(X.TONES.powers, x, y) <= 1);
// registers and the trick
eq(X.RING.join(""), "1000010010110011111000110111010");
eq(new Set(upto(31).map((i) => X.window(i).join(""))).size, 31), eq(new Set(upto(31).map((i) => X.card(X.window(i)).slice(0, 2).join(""))).size, 31);
for (const i of upto(31)) eq(X.card(X.window(i))[2], X.RING[i]);
for (const k of [2, 3, 4, 5, 6, 7]) {
  let full = 0;
  for (const m of upto(2 ** (k - 1))) {
    const c = [1, ...upto(k - 1).map((i) => (m >> i) & 1)], w = X.words(c), n = 2 ** k - 1;
    if (w.length !== n) continue;
    full++, eq(c.reduce((a, b) => a + b) % 2, 0);
    const r = w.map((v) => v[0]), copies = upto(n).map((s) => upto(n).map((i) => r[(i + s) % n]).join(""));
    eq(r.filter(Boolean).length, 2 ** (k - 1));
    if (k < 7) for (const s of from(1, n - 1)) { const sum = upto(n).map((i) => (r[i] + r[(i + s) % n]) % 2); assert(copies.includes(sum.join(""))), eq(sum.filter(Boolean).length, 2 ** (k - 1)); }
  }
  assert(full >= 1); if (k === 5) eq(full, 6);
}
{ const r = X.words([1, 1, 0]).map((w) => w[0]); eq(r.join(""), "1001011"); const z = upto(7).filter((i) => !r[i]); eq(z, [1, 2, 4]), eq(sorted(z.flatMap((a) => z.flatMap((b) => (a === b ? [] : [mod(a - b, 7)])))), from(1, 6)); }
eq(2 ** (2 ** 4 - 5), 2048);
{ // de Bruijn's count for words of 3 and 4 digits, by trying all rings
  for (const [k, want] of [[3, 2], [4, 16]]) { const n = 2 ** k; let c = 0; for (const m of upto(2 ** n)) { const s = new Set(); for (const i of upto(n)) s.add(upto(k).reduce((a, j) => 2 * a + ((m >> ((i + j) % n)) & 1), 0)); if (s.size === n) c++; } eq(c / n, want); }
}
// shares: every division of a clock of N hours into shares
const divide = (N, act) => { const o = Array(N).fill(0), used = []; const go = () => { const a = o.indexOf(0); if (a < 0) return act(used); for (const d of from(1, N).filter((e) => N % e === 0)) { const s = upto(N / d).map((i) => (a + i * d) % N); if (s.some((x) => o[x])) continue; s.forEach((x) => (o[x] = 1)), used.push([a, d]), go(), used.pop(), s.forEach((x) => (o[x] = 0)); } }; go(); };
for (const N of [4, 6, 8, 9, 10, 12, 16, 18]) divide(N, (u) => { if (u.length < 2) return; const m = Math.max(...u.map((x) => x[1])), top = u.filter((x) => x[1] === m); assert(top.length >= 2); if (top.length === 2) eq([m % 2, mod(top[0][0] - top[1][0], m)], [0, m / 2]); });
assert(upto(12).every((x) => x % 2 === 0 || x % 3 === 0 || x % 4 === 1 || x % 6 === 5 || x % 12 === 7));
// gaps, with whole numbers on a ring of M places
for (const M of [97, 360, 1000]) for (const a of from(1, M - 1)) for (const N of from(2, Math.min(60, M / gcd(a, M)))) { const s = sorted(upto(N).map((i) => (i * a) % M)), g = sorted(new Set(X.gaps(s, M))); assert(g.length <= 3); if (g.length === 3) eq(g[2], g[0] + g[1]); }
for (const a of from(900, 1800)) assert(X.lengths(a, 230).length <= 3);
const f = Math.log2(1.5); eq(f.toFixed(5), "0.58496");
eq(from(2, 60).filter((N) => { const s = upto(N).map((i) => (i * f) % 1).sort((a, b) => a - b); return new Set(s.map((x, i) => (((s[(i + 1) % N] - x) + 1) % 1).toFixed(9))).size === 2; }), [2, 3, 5, 7, 12, 17, 29, 41, 53]);
// the problems
{ const reach = (g) => { const s = new Set(["0,0,0"]); for (const k of s) for (const b of g) s.add(k.split(",").map((v, i) => (+v + b[i]) % [6, 10, 15][i]).join()); return s.size; }; eq(reach([[1, 1, 1]]), 30);
  // first group: 2 and 3 of the first wheel, 5 of the second; second group: 2 of the second wheel, 3 and 5 of the third
  eq(reach([[1, 6, 0], [0, 5, 1]]), 900); }
{ const M = 143 * 12; let bad = 0; for (const j of upto(143)) if ((11 * j) % 143) bad++; eq(bad, 132), eq(143, 11 * 13), eq((12 * 12 * 1) % 143, 1), assert(M); }
eq(from(5, 400).filter((n) => from(1, n - 1).filter((k) => gcd(k, n) === 1).length === 4), [5, 8, 10, 12]);
console.log("cyclic: right");

// Gilbert's and Welch's rows of tones: at most one tone agrees after a shift of the third row, and more for the second
{
  let most = { three: 0, powers: 0 };
  for (const k of ["three", "powers"]) for (let dx = -9; dx <= 9; dx++) for (let dy = -9; dy <= 9; dy++) if (dx || dy) most[k] = Math.max(most[k], X.meet(X.TONES[k], dx, dy));
  assert(most.powers === 1 && most.three > 1);
}
// three gaps: the largest is the sum of the two others, also for fractions
for (const N of [97, 360, 1000]) for (let a = 1; a < N; a++) {
  const period = N / X.gcd(a, N);
  for (let n = 2; n <= Math.min(40, period); n++) {
    const l = [...new Set(X.gaps(X.row(n, a, N), N))].sort((x, y) => x - y);
    assert(l.length < 3 || (l.length === 3 && l[2] === l[0] + l[1]));
  }
}
// the code of the first satellite: the sum of two full rings with 1023 digits
{
  const run = (taps) => {
    const r = Array(10).fill(1), out = [];
    for (let i = 0; i < 1023; i++) out.push(r[9]), r.unshift(taps.reduce((a, t) => a ^ r[t - 1], 0)), r.pop();
    return out;
  };
  const one = run([3, 10]), two = run([2, 3, 6, 8, 9, 10]), code = one.map((d, i) => d ^ two[X.mod(i - 5, 1023)]);
  assert(code.slice(0, 10).join("") === "1100100000");
  const differ = (c) => new Set(Array.from({ length: 1022 }, (_, s) => c.filter((d, i) => d !== c[(i + s + 1) % 1023]).length));
  assert([...differ(one)].join() === "512" && [...differ(code)].sort().join() === "480,512,544");
}
