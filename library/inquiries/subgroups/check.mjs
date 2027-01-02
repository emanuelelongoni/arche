// By numbers: what the pieces and the text say.
import assert from "node:assert/strict";
import * as X from "./math.js";
const eq = assert.deepEqual, upto = (n) => [...Array(n).keys()], perms = (n) => { const out = [], go = (p) => (p.length === n ? out.push(p) : upto(n).forEach((x) => !p.includes(x) && go([...p, x]))); go([]); return out; };
const sign = (p) => (p.reduce((s, x, i) => s + p.slice(i + 1).filter((y) => y < x).length, 0) % 2 ? -1 : 1);
// the tile: a group with eight elements, ten subgroups, each found by painting triangles; seven by painting corners
{
  const M = X.MOVES.map(([, f]) => upto(8).map(f)), key = new Set(M.map(String));
  eq(key.size, 8);
  for (const a of M) for (const b of M) assert(key.has(String(b.map((x) => a[x]))));
  const found = new Set(upto(256).map((s) => X.kept(upto(8).map((k) => (s >> k) & 1)).join()));
  eq([...found].map((x) => x.split(",").length).sort(), [1, 2, 2, 2, 2, 2, 4, 4, 4, 8]);
  // the corner k stands between the triangles 2k and 2k + 1
  const c = new Set(upto(256).map((s) => X.kept(upto(8).map((k) => (s >> (2 * (k >> 1))) & 3)).join()));
  eq(c.size, 7), assert(!c.has("0,1,2,3") && !c.has("0,2") && !c.has("0,2,4,5"));
}
// even shuffles: every rule of length n - 2 is kept by all, and one of length n - 1 is not
for (const n of [3, 4, 5]) {
  const P = perms(n), E = P.filter((p) => sign(p) === 1), orbit = (G, row) => new Set(G.map((g) => row.map((x) => g[x]).join()));
  const rows = (k) => (k ? rows(k - 1).flatMap((r) => upto(n).map((x) => [...r, x])) : [[]]);
  for (const r of rows(n - 2)) eq(orbit(E, r).size, orbit(P, r).size);
  const long = orbit(E, upto(n - 1));
  eq(P.filter((g) => [...long].every((r) => long.has(r.split(",").map((x) => g[x]).join()))).length, E.length);
}
// the net: exactly six shuffles of the points keep all arrows
eq(perms(6).filter((f) => upto(6).every((x) => [X.R, X.F].every((s) => f[X.mul(x, s)] === X.mul(f[x], s)))).length, 6);
eq(new Set([0, X.R, X.mul(X.R, X.R), X.F, X.mul(X.R, X.F), X.mul(X.mul(X.R, X.R), X.F)]).size, 6);
// the staircase of the six cards
eq(X.GROUP.length, 120), eq(X.heights(6), [6, 5, 4, 1, 1, 1]);
eq(new Set(X.GROUP.map(({ p }) => p.slice(0, 3).join())).size, 120);
for (const { p, w } of X.GROUP) eq([...w].reduce((q, k) => q.map((x) => (k === "a" ? X.A : X.B)[x]), upto(6)), p);
eq([0, 1, 2, 3, 4].map((x) => (x ? upto(5).find((y) => (x * y) % 5 === 2) : 5)), X.B.slice(0, 5)); // b is 2/x
{ // the procedure puts right exactly the 120 orders
  let n = 0;
  for (const q of perms(6)) {
    let cards = q, i = 0;
    for (; i < 6; i++) { const e = X.stair(i, cards.indexOf(i)); if (!e) break; cards = X.play(cards, e.p); eq(cards.slice(0, i + 1), upto(i + 1)); }
    n += i === 6;
  }
  eq(n, 120);
}
eq(upto(53).reduce((a, b) => a + b), 1378);
{ let f = 1n; for (let i = 1n; i <= 52n; i++) f *= i; assert(f > 10n ** 67n); }
{ // Schreier's elements generate what keeps the first card
  const G = X.GROUP.map((g) => g.p), t = upto(6).map((p) => (p ? G.find((g) => g[0] === p) : upto(6))), inv = (g) => upto(6).map((i) => g.indexOf(i)), after = (g, h) => h.map((x) => g[x]);
  const s = [X.A, X.B].flatMap((m) => upto(6).map((p) => after(inv(t[m[p]]), after(m, t[p]))));
  assert(s.every((g) => g[0] === 0)), eq(X.all(Object.fromEntries(s.map((g, i) => [String.fromCharCode(97 + i), g]))).length, 20);
}
// the grid: density, and the number of subgroups
for (const [u, v] of [[[2, 1], [-1, 2]], [[3, 1], [1, -2]], [[2, 2], [4, 1]], [[4, 2], [0, 3]]]) {
  const D = Math.abs(X.det(u, v)); let n = 0;
  for (const x of upto(D)) for (const y of upto(D)) n += X.marked(u, v, [x, y]);
  eq(n, D);
  for (const i of [-2, -1, 0, 1, 2]) for (const j of [-2, 0, 1, 3]) assert(X.marked(u, v, [i * u[0] + j * v[0], i * u[1] + j * v[1]]));
}
assert(X.marked([2, 4], [3, 6], [1, 2]) && !X.marked([2, 4], [4, 8], [1, 2]) && !X.marked([2, 4], [3, 6], [1, 1]) && X.marked([0, 0], [0, 3], [0, -3]) && !X.marked([0, 0], [0, 0], [1, 0]) && X.marked([0, 0], [0, 0], [0, 0]));
for (const n of [2, 3, 4, 5, 6]) { // subgroups of index n contain n times the grid: count them in the clock with n times n points
  const all = new Set();
  for (const a of upto(n * n)) for (const b of upto(n * n)) {
    const s = new Set(); for (const i of upto(n)) for (const j of upto(n)) s.add(((i * (a % n) + j * (b % n)) % n) * n + ((i * Math.floor(a / n) + j * Math.floor(b / n)) % n));
    if (s.size === n) all.add([...s].sort((x, y) => x - y).join());
  }
  eq(all.size, upto(n + 1).filter((d) => d && n % d === 0).reduce((x, y) => x + y));
}
eq([1, 2, 3, 4, 6, 12].reduce((a, b) => a + b), 28);
eq(new Set([0, 1, -1, 2, -2].map((x) => X.mod(x, 5))).size, 5);
{ const s = []; for (let x = -2; x <= 2; x++) for (let y = -2; y <= 2; y++) if (Math.abs(x) + Math.abs(y) <= 2) s.push(X.mod(x + 5 * y, 13)); eq([s.length, new Set(s).size], [13, 13]); }
// lines on the board
for (const p of [2, 3, 5]) { const l = new Set(); for (const x of upto(p)) for (const y of upto(p)) if (x || y) l.add(X.lineOf(p, [x, y]).map(String).sort().join("|")); eq(l.size, p + 1); }
eq([2, 3, 5].map((p) => X.bare(p, [])), [4, 9, 25]), eq(X.bare(3, [[1, 0]]), 6), eq(X.bare(3, [[1, 0], [0, 1], [1, 1], [1, 2]]), 0);
// b, a, b, a, a, a, b, a doubles; and with p = 3 the two maps give only 12 of 24
eq([..."babaaaba"].reduce((q, k) => q.map((x) => (k === "a" ? X.A : X.B)[x]), upto(6)), [0, 2, 4, 1, 3, 5]);
eq(X.all({ a: [1, 2, 0, 3], b: [3, 2, 1, 0] }).length, 12);
// the even shuffles of four cards: no four of the smaller subgroups cover them
{
  const E = perms(4).filter((p) => sign(p) === 1), k = (p) => p.join(), gen = (l) => new Set(X.all(Object.fromEntries(l.map((g, i) => [i, g]))).map(({ p }) => k(p)));
  const subs = [...new Map(E.flatMap((g) => E.map((h) => gen([g, h]))).filter((s) => s.size < 12).map((s) => [[...s].sort().join("|"), s])).values()];
  const least = (left) => (left.size ? 1 + Math.min(...subs.filter((s) => s.has([...left][0])).map((s) => least(new Set([...left].filter((x) => !s.has(x)))))) : 0);
  eq(least(new Set(E.map(k))), 5);
}
// the field of the grid stays in the view: heads up to 3, points up to 6, 36 units each
assert(6 * 36 + 9 < 230);
// less than one half more, for all sets on clocks and among the shuffles of three cards
for (const n of [6, 7, 8, 9, 10, 12]) for (let s = 1; s < 1 << n; s++) {
  const A = upto(n).filter((i) => (s >> i) & 1), m = X.sums(n, A).length;
  if (2 * m >= 3 * A.length) continue;
  const H = new Set(A.flatMap((a) => A.map((b) => X.mod(b - a, n))));
  assert([...H].every((a) => [...H].every((b) => H.has((a + b) % n))) && H.size === m && 2 * A.length > H.size);
}
for (let s = 1; s < 64; s++) {
  const A = upto(6).filter((i) => (s >> i) & 1), AA = new Set(A.flatMap((a) => A.map((b) => X.mul(a, b)))), inv = (a) => upto(6).find((b) => X.mul(a, b) === 0);
  if (2 * AA.size >= 3 * A.length) continue;
  const H = new Set(A.flatMap((a) => A.map((b) => X.mul(inv(a), b))));
  assert([...H].every((a) => [...H].every((b) => H.has(X.mul(a, b)))) && H.size === AA.size && 2 * A.length > H.size);
}
// steps
assert(X.reach(0.4, 20).length === 11 && X.reach(Math.SQRT2, 40).length > 60);
// the problems: the even shuffles of four cards, and the superfluous hours
{
  const E = perms(4).filter((p) => sign(p) === 1), sq = new Set(E.map((p) => p.map((x) => p[x]).join()));
  eq(sq.size, 9);
  const gen = (l) => l.reduce(X.gcd, 12) === 1, need = upto(12).filter((x) => { for (let s = 0; s < 4096; s++) { const l = upto(12).filter((i) => (s >> i) & 1); if (gen([x, ...l]) && !gen(l)) return true; } return false; });
  eq(upto(12).filter((x) => !need.includes(x)), [0, 6]);
}
console.log("subgroups: right");
