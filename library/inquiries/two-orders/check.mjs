// By numbers: what the pieces and the text say.
import assert from "node:assert/strict";
import * as X from "./math.js";
const R = (n) => Array.from({ length: n }, (_, i) => i), eq = assert.equal, same = assert.deepEqual, rnd = (n) => Math.floor(Math.random() * n);

// buses: one sentence, there and back, useful buses
for (let k = 0; k < 400; k++) {
  const B = k ? R(rnd(7)).map(() => { const a = rnd(20); return [a, a + 1 + rnd(20)]; }) : X.BUSES, T = R(k ? 42 : 121);
  for (const t of T) for (const s of T) eq(X.arrive(B, t) <= s, t <= X.leave(B, s));
  const uniq = [...new Map(B.map((b) => [String(b), b])).values()], use = uniq.filter((b) => !uniq.some((c) => c !== b && c[0] >= b[0] && c[1] <= b[1]));
  const num = (a, b) => a - b, vals = (l) => [...new Set(l)].filter(Number.isFinite).sort(num);
  same(vals(T.map((t) => X.arrive(B, t))), vals(use.map((b) => b[1])));
  same(vals(T.map((s) => X.leave(B, s))), vals(use.map((b) => b[0])));
  for (const [a, b] of use) { eq(X.arrive(B, a), b); eq(X.leave(B, b), a); }
}
for (let y = -60; y < 200; y++) for (const a of [1, 2, 3, 7]) for (const b of [1, 2, 5]) eq(Math.floor(Math.floor(y / a) / b), Math.floor(y / (a * b)));
// path
for (let k = 0; k < 300; k++) { let f = [0, 0, 2, 3, 3, 5, 5, 6]; for (let i = 0; i < 9; i++) f = X.raise(f, rnd(8), 1 + rnd(8)); assert(f.every((v, i) => !i || f[i - 1] <= v)); const [r, u] = X.split(f); same(r, f.map((v, i) => i + 1 + v)); same(u, R(f[7]).map((m) => m + 1 + f.filter((v) => v < m + 1).length)); same([...r, ...u].sort((a, b) => a - b), R(8 + f[7]).map((i) => i + 1)); }
const N = 3000, non = R(N).map((i) => i + 1).filter((v) => !Number.isInteger(Math.sqrt(v)));
non.forEach((v, i) => eq(v, i + 1 + Math.round(Math.sqrt(i + 1))));
eq(non[99], 110);
const miss = new Set(R(N).map((i) => i + 1 + Math.floor(Math.sqrt(i + 1))));
same(R(200).map((i) => i + 1).filter((v) => !miss.has(v)), R(13).map((m) => (m + 1) ** 2 + m).filter((v) => v <= 200));
for (const a of [Math.SQRT2, Math.PI, 0.3 * Math.SQRT2, (1 + Math.sqrt(5)) / 2]) { const c = {}; for (let n = 1; n < N; n++) for (const v of [Math.floor(n * (1 + a)), Math.floor(n * (1 + 1 / a))]) c[v] = (c[v] ?? 0) + 1; for (let v = 1; v < 900; v++) eq(c[v], 1); }
// discs: the triangle answers itself; going back contains the houses; the third answer is the first
const d = (p, q) => Math.hypot(p[0] - q[0], p[1] - q[1]), E = X.askTwice(X.EVEN);
E.wells.forEach((p, i) => assert(d(p, E.houses[i]) < 1e-2));
assert(Math.max(...E.wells.flatMap((p) => E.wells.map((q) => d(p, q)))) < 1 + 1e-9);
for (let k = 0; k < 60; k++) { const P = R(3).map(() => [Math.random() * 1.2, Math.random() * 1.2]), A = X.askTwice(P); if (!A) continue; const c = X.around(P).c; A.wells.forEach((w) => P.forEach((p) => assert(d(w, p) < 1 + 1e-9))); X.fits(A.houses, c).forEach((p, i) => assert(d(p, A.wells[i]) < 0.03)); }
// prices: the market, one answer after another, two workshops
for (let k = 0; k < 200; k++) {
  const f = k ? R(7).map(() => rnd(13)) : X.COSTS, g = X.seen(f);
  f.forEach((v, x) => { assert(g[x] <= v + 1e-9); });
  for (const p of X.PRICES) { assert(Math.abs(X.earn(g, p) - X.earn(f, p)) < 1e-9); for (const x of X.made(f, p)) assert(Math.abs(g[x] - f[x]) < 1e-9); }
  const h = R(7).map(() => rnd(13)), F = R(13).map((n) => Math.min(...R(7).filter((x) => n - x >= 0 && n - x < 7).map((x) => f[x] + h[n - x])));
  for (const p of X.PRICES) eq(X.earn(F, p), X.earn(f, p) + X.earn(h, p));
}
assert(X.seen(X.COSTS)[2] < X.COSTS[2]);
// keys
for (let m = 2; m < 12; m++) assert(X.reach(m).has(2027 % m));
same([...X.reach(12)].sort((a, b) => a - b), [1, 3, 5, 9]); eq(2027 % 12, 11); eq(2027, 12 * 168 + 11);
for (let m = 2; m < 60; m++) eq(X.reach(m, [(x) => x + 1]).size, m);
{ const S = new Set([1]); for (const x of S) for (const k of X.KEYS) if (k(x) < 3000) S.add(k(x)); assert(!S.has(2027) && !S.has(17) && !S.has(4)); same([...S].sort((a, b) => a - b).slice(0, 8), [1, 3, 5, 9, 13, 15, 21, 27]); }
// gates: every clone on at most three inputs that the piece offers, against the five reasons
const at3 = (g) => { const I = X.inputs(3); return (t) => I.map((_, v) => g.f(...t.map((u) => u[v]))); };
const P3 = R(3).map((i) => X.inputs(3).map((v) => v[i])), key = (t) => t.join("");
const closure = (box) => { const S = new Map(P3.map((t) => [key(t), t])); let grew = true; while (grew) { grew = false; for (const g of box) { const L = [...S.values()], go = (a) => { if (a.length === g.n) { const t = at3(g)(a); if (!S.has(key(t))) { S.set(key(t), t); grew = true; } return; } for (const t of L) go([...a, t]); }; if (S.size < 256) go([]); } } return S.size; };
const small = X.GATES.filter((g) => g.n < 3), all = (b) => X.REASONS.every(([, , t]) => b.some((g) => !t(g)));
for (let v = 1; v < 2 ** small.length; v++) { const b = small.filter((_, i) => (v >> i) & 1); eq(closure(b) === 256, all(b), b.map((g) => g.name).join()); }
const two = R(16).map((v) => ({ n: 2, f: (x, y) => (v >> (x + 2 * y)) & 1 })).filter((g) => all([g]));
same(two.map((g) => X.table(g)), [[1, 0, 0, 0], [1, 1, 1, 0]]);
const not = X.GATES[2], maj = X.GATES[5];
for (let v = 0; v < 256; v++) { const g = { n: 3, f: (x, y, z) => (v >> (x + 2 * y + 4 * z)) & 1 }; eq(all([not, maj, g]), !X.has(g)[3]); }
// circles of friends: own answer = nobody can be added
for (let v = 0; v < 1024; v++) { const K = (i, j) => i === j || ((v >> [0, 0, 1, 3, 6][Math.max(i, j)] + Math.min(i, j)) & 1) === 1, sets = R(32).map((s) => R(5).filter((i) => (s >> i) & 1)), cl = (A) => A.every((a) => A.every((b) => K(a, b))); for (const A of sets) { const star = R(5).filter((y) => A.every((a) => K(a, y))); eq(String(star) === String(A), cl(A) && R(5).every((y) => A.includes(y) || !A.every((a) => K(a, y)))); } }
// sharing a load
for (const [a, b, n] of [[1, 2, 3], [0.5, 4, 7]]) { const c = 1 / (1 / a + 1 / b), x = (c * n) / a; assert(Math.abs(a * x * x + b * (n - x) ** 2 - c * n * n) < 1e-9); for (let t = -50; t < 50; t++) assert(a * t * t + b * (n - t) ** 2 >= c * n * n - 1e-9); }
eq("286386577668298411128469151667598498812366".length, 42);
console.log("two-orders: all right");
