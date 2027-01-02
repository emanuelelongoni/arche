// By numbers: what the pieces and the text say.
import assert from "node:assert/strict";
import * as X from "./math.js";
const eq = assert.deepEqual, { same, then, back, rings, shape, swap } = X, upto = same, from = (a, b) => upto(b - a + 1).map((x) => x + a), sum = (l) => l.reduce((a, b) => a + b, 0);
const all = (n) => (n ? all(n - 1).flatMap((p) => upto(n).map((i) => [...p.slice(0, i), n - 1, ...p.slice(i)])) : [[]]), str = String, fact = (n) => (n < 2 ? 1 : n * fact(n - 1));
const S = Object.fromEntries(from(1, 7).map((n) => [n, all(n)])), pairsOf = (n) => upto(n).flatMap((a) => from(a + 1, n - 1).map((b) => [a, b])), power = (p, k) => (k ? then(p, power(p, k - 1)) : same(p.length));
// steps from order: how far each arrangement is, by moves that change the row
const far = (n, moves) => { const d = new Map([[str(same(n)), 0]]), q = [same(n)]; for (const p of q) for (const m of moves) { const r = m(p); if (!d.has(str(r))) d.set(str(r), d.get(str(p)) + 1), q.push(r); } return d; };
const change = (a, b) => (p) => { const r = [...p]; [r[a], r[b]] = [r[b], r[a]]; return r; };
for (const n of [3, 4, 5, 6]) {
  const near = far(n, upto(n - 1).map((k) => change(k, k + 1))), any = far(n, pairsOf(n).map(([a, b]) => change(a, b)));
  for (const p of S[n]) {
    const I = X.crossed(p), T = n - rings(p).length, D = sum(p.map((x, i) => Math.abs(x - i)));
    eq(near.get(str(p)), I), eq(any.get(str(p)), T), assert(D <= 2 * I && D >= I + T);
    for (const [a, b] of pairsOf(n)) { const r = rings(p), same_ = r.some((c) => c.includes(a) && c.includes(b)); eq(rings(change(a, b)(p)).length, r.length + (same_ ? 1 : -1)); }
  }
  eq(X.crossed(same(n).reverse()), (n * (n - 1)) / 2), eq(n - rings(same(n).reverse()).length, Math.floor(n / 2));
}
eq(S[5].filter((p) => X.crossed(p) % 2).length, 60), eq(X.walk(5, [0, 1]), [1, 2, 0, 3, 4]);
// shortest ways and trees
for (const n of [2, 3, 4, 5]) {
  const ways = new Map(), P = pairsOf(n), go = (p, used) => {
    if (used.length === n - 1) { const one = rings(p).length === 1, piece = upto(n); for (const [a, b] of used) { const [u, v] = [piece[a], piece[b]]; piece.forEach((x, i) => x === v && (piece[i] = u)); } eq(one, new Set(piece).size === 1); if (one) ways.set(str(p), (ways.get(str(p)) ?? 0) + 1); return; }
    for (const [a, b] of P) go(then(p, swap(n, a, b)), [...used, [a, b]]);
  };
  go(same(n), []), eq(ways.size, fact(n - 1)), assert([...ways.values()].every((w) => w === n ** (n - 2)));
  const star = new Set(S[n - 1].map((o) => str(o.reduce((p, a) => then(p, swap(n, 0, a + 1)), same(n))))); eq(star.size, fact(n - 1));
}
eq([5 ** 3, 6 ** 4], [125, 1296]);
// minds: held[b] is the mind in body b, X and Y are the bodies n and n + 1
for (const n of [2, 3, 4, 5, 6]) for (const p of S[n]) {
  const held = [...p, n, n + 1], used = new Set(), R = rings(p).filter((r) => r.length > 1);
  const go = (a, b) => { const k = [a, b].sort((x, y) => x - y).join(); assert(!used.has(k) && b >= n || a >= n), assert(!used.has(k)), used.add(k), ([held[a], held[b]] = [held[b], held[a]]); };
  for (const r of R) { // body r[j + 1] holds the mind r[j]
    const c = [...r].reverse(), k = c.length, x = held.indexOf(n), y = held.indexOf(n + 1); // each helper is called by the mind it holds
    go(x, c[0]), go(y, c[1]); for (let j = k - 1; j >= 1; j--) go(x, c[j]); go(y, c[0]);
  }
  if (R.length % 2) go(n, n + 1);
  eq(held, same(n + 2)), eq(used.size, sum(R.map((r) => r.length)) + 2 * R.length + (R.length % 2));
}
// two rounds
const rounds = (n) => S[n].filter((p) => p.every((j, i) => p[j] === i));
for (const n of [3, 4, 5, 6, 7]) { const c = upto(n).map((i) => (i + 1) % n); const u = rounds(n).filter((r) => { const v = then(back(r), c); return v.every((j, i) => v[j] === i); }); eq(u.length, n); for (const r of u) eq(then(then(r, c), r), back(c)); }
for (const n of [3, 4, 5]) { const R = rounds(n), two = new Set(R.flatMap((u) => R.map((v) => str(then(u, v))))); eq(two.size, fact(n)); }
eq(rounds(4).length, 10);
// only even rings, and coins
for (const n of [2, 4, 6]) { let odd = 1, c = 1; for (let i = 1; i < n; i += 2) odd *= i; for (const i of from(1, n / 2)) c = (c * (n / 2 + i)) / i; const k = S[n].filter((p) => shape(p).every((l) => l % 2 === 0)).length; eq(k, odd ** 2), assert(Math.abs(k / fact(n) - c / 2 ** n) < 1e-12); }
// doubles
for (const n of from(1, 7)) { const sq = new Set(S[n].map((p) => str(then(p, p)))); for (const p of S[n]) { const s = shape(p); eq(shape(then(p, p)), X.double(s)), eq(sq.has(str(p)), from(1, n).every((l) => l % 2 || s.filter((x) => x === l).length % 2 === 0)); } }
{
  const N = "A 2 3 4 5 6 7 8 9 10 J Q K".split(" "), out = "10 9 Q 8 K 3 4 A 5 J 6 2 7".split(" "), once = "9 A 4 Q J 7 3 2 10 5 K 8 6".split(" "), p = N.map((c) => out.indexOf(c)), h = N.map((c) => once.indexOf(c));
  eq(rings(p).map((r) => r.map((i) => i + 1)), [[1, 8, 4, 7, 13, 5, 9, 2, 12, 3, 6, 11, 10]]), eq(then(h, h), p), eq(power(p, 7), h);
}
{ // the largest least common multiple, by sums of prime powers
  const g = [...Array(53)].map(() => 1); for (const q of from(2, 52).filter((x) => from(2, x - 1).every((d) => x % d))) for (let n = 52; n >= q; n--) for (let k = q; k <= n; k *= q) g[n] = Math.max(g[n], k * g[n - k]);
  eq(g[52], 180180), eq(g.slice(1, 13), [1, 2, 3, 4, 6, 6, 12, 15, 20, 30, 30, 60]), eq([4 + 5 + 7 + 9 + 11 + 13, X.repeat([4, 5, 7, 9, 11, 13])], [49, 180180]);
}
// six
{
  const key = (r) => r.map((g) => g.join("")).sort().join(" "), meet = (r, s) => r.filter((g) => s.some((h) => str(g) === str(h))).length;
  eq([X.ROUNDS.length, X.SCHEDULES.length], [15, 6]);
  for (const r of X.ROUNDS) eq(X.ROUNDS.filter((s) => meet(r, s) === 0).length, 8), eq(X.ROUNDS.filter((s) => meet(r, s) === 1).length, 6);
  for (const s of X.SCHEDULES) for (const t of X.SCHEDULES) if (s !== t) eq(s.filter((r) => t.some((q) => key(q) === key(r))).length, 1);
  for (const [a, b] of pairsOf(6)) eq(shape(X.act(swap(6, a, b))), [2, 2, 2]);
  const seen = new Set(S[6].map((p) => str(X.act(p)))); eq(seen.size, 720);
  for (const p of S[6].slice(0, 60)) for (const q of S[6].slice(300, 340)) eq(X.act(then(p, q)), then(X.act(p), X.act(q)));
}
for (const n of from(4, 60)) for (const k of from(2, Math.floor(n / 2))) { let l = 1n; for (let i = n - 2; i >= n - 2 * k + 1; i--) l *= BigInt(i); let r = 2n ** BigInt(k - 1); for (const i of from(1, k)) r *= BigInt(i); eq(l === r, n === 6 && k === 3); }
// the problems
const rising = (p) => { const b = p.map(() => 1); p.forEach((x, i) => { for (let j = 0; j < i; j++) if (p[j] < x) b[i] = Math.max(b[i], b[j] + 1); }); return Math.max(...b); };
for (const n of [3, 4, 5, 6]) { const d = far(n, upto(n).flatMap((i) => upto(n).map((j) => (p) => { const r = [...p], [x] = r.splice(i, 1); r.splice(j, 0, x); return r; }))); for (const p of S[n]) eq(d.get(str(p)), n - rising(p)); }
for (const p of S[4]) for (const q of S[4]) eq(shape(then(p, q)), shape(then(q, p)));
for (const n of [4, 5, 6, 7]) { const d = far(n, from(2, n).map((k) => (p) => [...p.slice(0, k).reverse(), ...p.slice(k)])), most = Math.max(...d.values()); assert(most >= n && most <= 2 * n - 3); const e = from(1, n).filter((x) => x % 2 === 0), o = from(1, n).filter((x) => x % 2), pile = n % 2 ? [...o, ...e] : [...e, ...o]; assert([...pile, n + 1].every((x, i, l) => !i || Math.abs(x - l[i - 1]) > 1)), assert(d.get(str(pile.map((x) => x - 1))) >= n); }
console.log("cycles: right");
