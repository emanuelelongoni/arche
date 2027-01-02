// By numbers: what the pieces and the text say.
import assert from "node:assert/strict";
import * as X from "./math.js";
const eq = assert.deepEqual, near = (a, b, e = 1e-9) => assert(Math.abs(a - b) < e, `${a} is not ${b}`), upto = (n) => Array.from({ length: n }, (_, i) => i + 1), any = (n) => Math.floor(Math.random() * n);
const binom = (n, k) => { let r = 1; for (let i = 1; i <= k; i++) r = (r * (n - k + i)) / i; return Math.round(r); };
const pile = (list) => { const m = {}; for (const x of list) m[x] = (m[x] ?? 0) + 1; return m; };

// dice
for (let k = 0; k < 200; k++) { const w = upto(6).map(() => any(6)); if (w.some(Boolean)) X.dice(w).hour.forEach((c) => near(c, 1 / 6)); }
eq(X.dice(Array(6).fill(1)).total.map((c) => Math.round(36 * c)), [1, 2, 3, 4, 5, 6, 5, 4, 3, 2, 1]);
eq([3, 6].flatMap((a) => [1, 2, 3].map((b) => (a + b > 6 ? a + b - 6 : a + b))).sort(), [1, 2, 3, 4, 5, 6]);
{ const p = 0.3, q = 0.83; near(p * q + (1 - p) * (1 - q) - p * (1 - q) - (1 - p) * q, (1 - 2 * p) * (1 - 2 * q)); }
// powers modulo 13
eq(upto(12).map((x) => (x * x) % 13), [1, 4, 9, 3, 12, 10, 10, 12, 3, 9, 4, 1]);
eq(pile(upto(12).map((x) => x ** 3 % 13)), { 1: 3, 5: 3, 8: 3, 12: 3 }), eq(upto(12).filter((x) => x ** 3 % 13 === 1), [1, 3, 9]);
// tables
for (const p of [2, 3, 5]) {
  const n = Array(p).fill(0);
  for (let a = 0; a < p; a++) for (let b = 0; b < p; b++) for (let c = 0; c < p; c++) for (let d = 0; d < p; d++) n[X.mod(a * d - b * c, p)]++;
  eq(n, [p ** 3 + p ** 2 - p, ...Array(p - 1).fill(p ** 3 - p)]);
}
eq([2 ** 3 - 2, 8 + 4 - 2], [6, 10]);
// circles
for (const p of [3, 5, 7, 11, 13, 17, 19]) {
  const root = upto(p - 1).some((x) => (x * x + 1) % p === 0), n = Array.from({ length: p }, (_, c) => X.circle(p, c).length);
  eq(n, [root ? 2 * p - 1 : 1, ...Array(p - 1).fill(root ? p - 1 : p + 1)]);
}
// more than half, on a clock and among the shuffles of three
for (let S = 0; S < 4096; S++) {
  const s = [...Array(12).keys()].filter((i) => (S >> i) & 1);
  if (s.length === 7) eq(new Set(s.flatMap((a) => s.map((b) => (a + b) % 12))).size, 12);
}
// three friends, and the shuffle
near(2 / (3 / 4), 8 / 3);
eq(Object.values(pile(X.runs(3, false).map((r) => X.run(r).join("")))).sort(), [4, 4, 4, 5, 5, 5]);
for (const n of [3, 4, 5]) {
  const m = pile(X.runs(n, false).map((r) => X.run(r).join(""))), fair = pile(X.runs(n, true).map((r) => X.run(r).join("")));
  assert(new Set(Object.values(m)).size > 1), eq(new Set(Object.values(fair)), new Set([1])), eq(Object.keys(fair).length, [6, 24, 120][n - 3]);
}
for (let n = 3n; n < 40n; n++) { let f = 1n; for (let i = 2n; i <= n; i++) f *= i; assert(n ** n % f !== 0n); }
// the discs: always 72, so never all below six; the example with six everywhere
for (let S = 0; S < 4096; S++) {
  const m = upto(12).map((t) => X.matches([...Array(12).keys()].map((i) => (S >> i) & 1), t));
  eq(m.reduce((a, b) => a + b), 72), assert(Math.max(...m) >= 6);
}
eq(new Set(upto(12).map((t) => X.matches([1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0], t))), new Set([6]));
// the average of a moved set, for the turns of a clock and for the affine maps modulo 7
{
  const A = [0, 1, 3], B = [2, 3, 4, 6];
  let s = 0;
  for (let a = 1; a < 7; a++) for (let b = 0; b < 7; b++) s += A.filter((x) => B.includes((a * x + b) % 7)).length;
  near(s / 42, 12 / 7);
}
// a third without sums
const free = (l) => !l.some((a) => l.some((b) => l.includes(a + b)));
for (const p of [5, 11, 17, 101]) { const k = (p - 2) / 3, m = upto(p - 1).filter((h) => h > k && h <= 2 * k + 1); eq(m.length, k + 1); assert(!m.some((a) => m.some((b) => m.includes((a + b) % p)))); }
for (const l of [upto(9), [1, 2, 4, 5, 10, 20, 25, 50, 100], ...upto(60).map(() => [...new Set(upto(9).map(() => 1 + any(100)))])]) {
  assert(upto(100).every((t) => free(X.kept(l, t)))), assert(Math.max(...upto(100).map((t) => X.kept(l, t).length)) > l.length / 3);
}
{ // no four of 1 … 6, but three; free sets named in the text
  let most = 0;
  for (let S = 0; S < 64; S++) { const l = upto(6).filter((i) => (S >> (i - 1)) & 1); if (free(l)) most = Math.max(most, l.length); }
  eq(most, 3), assert(free([1, 3, 5])), assert(free(upto(100).filter((x) => x > 50)));
}
// the jailer: the plan, and that three squares have none
for (const n of [2, 4, 16]) for (let i = 0; i < 300; i++) {
  const c = upto(n).map(() => any(2)), key = any(n), j = X.reads(c) ^ key;
  c[j] = 1 - c[j];
  eq(X.reads(c), key);
}
{
  const good = (n) => { // all plans: a colour for each board, so that each board sees all colours
    const N = 2 ** n, f = Array(N).fill(-1);
    const fits = (b) => { const s = upto(n).map((i) => f[b ^ (1 << (i - 1))]).filter((c) => c >= 0); return new Set(s).size === s.length; };
    let found = 0;
    const go = (b) => { if (b === N) { found++; const p = Object.values(pile(f)); assert(p.length === n && p.every((x) => x === N / n)); return; } for (let c = 0; c < n; c++) { f[b] = c; if (upto(n).every((i) => fits(b ^ (1 << (i - 1))))) go(b + 1); } f[b] = -1; };
    go(0);
    return found;
  };
  assert(good(2) > 0), eq(good(3), 0), assert(good(4) > 0);
}
// the check of a product
for (let i = 0; i < 200; i++) {
  const n = 6, D = upto(n).map(() => Array(n).fill(0));
  for (let k = 0; k <= any(4); k++) D[any(n)][any(n)] = any(9) - 4;
  if (!D.flat().some(Boolean)) continue;
  let miss = 0;
  for (let S = 0; S < 64; S++) miss += D.every((r) => r.reduce((s, d, j) => s + d * ((S >> j) & 1), 0) === 0);
  assert(miss <= 32);
}
assert(20 * 3e6 < 1e9 / 10 && 2 ** -20 < 1e-6);
{ // the square: six of eight have the square 1
  const mul = ([a, s], [b, t]) => [X.mod(a + (s ? -b : b), 4), s ^ t], G = [0, 1, 2, 3].flatMap((a) => [[a, 0], [a, 1]]);
  eq(G.filter((g) => mul(g, g).join() === "0,0").length, 6), assert(G.some((g) => G.some((h) => mul(g, h).join() !== mul(h, g).join())));
}
// the broken calculator
eq(upto(100).filter((x) => X.lies(x % 100)).length, 10), assert(upto(100).every((x) => (X.says(x % 100) === X.f(x % 100)) !== X.lies(x % 100)));
for (let x = 0; x < 100; x++) assert(upto(100).filter((r) => X.corner(x, r % 100) !== X.f(x)).length <= 20);
{ let s = 0; for (let k = 5; k <= 9; k++) s += binom(9, k) * 0.2 ** k * 0.8 ** (9 - k); assert(s < 0.02 && s > 0.019); }
// chords: the three answers, and only one is the same everywhere
{
  const L = (rule) => upto(6000).map((i) => X.chord(rule, i)), share = (rule, ...c) => X.seen(L(rule), ...c).share;
  near(share("ends", 0, 0, 1), 1 / 3, 0.01), near(share("distance", 0, 0, 1), 1 / 2, 0.01), near(share("middle", 0, 0, 1), 1 / 4, 0.01);
  const off = { ends: 0, distance: 0, middle: 0 }, whole = { ends: 1 / 3, distance: 1 / 2, middle: 1 / 4 };
  for (const rule in off) for (const c of [[0, 0], [0.42, 0.3], [-0.62, 0], [0.1, -0.5]]) off[rule] = Math.max(off[rule], Math.abs(share(rule, ...c, 0.36) - whole[rule]));
  assert(off.distance < 0.025 && off.ends > 0.1 && off.middle > 0.15, JSON.stringify(off));
}
// widths, and the average number of crossings
{
  const mean = (kind) => { let s = 0; for (let i = 0; i < 3000; i++) s += X.crossings(X.figure(kind, 360), 2 * Math.PI * ((i * 0.7548776662466927) % 1), (i * 0.5698402909980532) % 1); return s / 3000; };
  for (const kind of ["ring", "three", "square"]) {
    const p = X.figure(kind, 7200);
    near(p.reduce((s, a, i) => s + Math.hypot(a[0] - p[(i + 1) % p.length][0], a[1] - p[(i + 1) % p.length][1]), 0), Math.PI, 1e-3);
    near(mean(kind), 2, 0.04);
  }
  for (let i = 0; i < 400; i++) for (const kind of ["ring", "three"]) eq(X.crossings(X.figure(kind), 0.013 + i * 0.0157, 0.0037 + (i * 0.618) % 1), 2);
}
// the problems
{ let ok = 0; const N = 40000; for (let i = 0; i < N; i++) { const s = [...Array(10).keys()]; for (let k = 0; k < 9; k++) { const j = k && s.includes(k) ? s.indexOf(k) : any(s.length); s.splice(j, 1); } ok += s[0] === 9; } near(ok / N, 0.5, 0.02); }
const subsets = (n, k) => { const s = Array(n).fill(0); for (let S = 0; S < 2 ** n; S++) { const l = [...Array(n).keys()].filter((i) => (S >> i) & 1); if (l.length === k) s[l.reduce((a, b) => a + b, 0) % n]++; } return s; };
for (const [p, k] of [[5, 2], [7, 3], [11, 4]]) eq(subsets(p, k), Array(p).fill(binom(p, k) / p));
eq(subsets(6, 2), [2, 3, 2, 3, 2, 3]);
for (const n of [1, 2, 3, 4, 5]) {
  let good = 0;
  for (let S = 0; S < 2 ** (2 * n + 1); S++) {
    const c = [...Array(2 * n + 1).keys()].map((i) => ((S >> i) & 1 ? 1 : -1));
    if (c.reduce((a, b) => a + b) !== 1) continue;
    const starts = c.filter((_, b) => { let h = 0; return c.every((_, i) => (h += c[(b + i) % c.length]) > 0); }).length;
    eq(starts, 1);
    let h = 0;
    good += c.every((x) => (h += x) > 0);
  }
  eq(good, binom(2 * n + 1, n) / (2 * n + 1)), eq(good, [1, 2, 5, 14, 42][n - 1]);
}
