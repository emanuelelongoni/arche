// By numbers: what the pieces and the text say.
import assert from "node:assert/strict";
import * as X from "./math.js";
const eq = assert.deepEqual, upto = (n) => [...Array(n).keys()], any = (n) => Math.floor(Math.random() * n);
const latin = (S) => S.every((r, i) => new Set(r).size === S.length && new Set(S.map((q) => q[i])).size === S.length);
const corners = (S) => { // the rule: three corners decide the fourth
  const m = new Map(), n = S.length;
  for (const r of upto(n)) for (const s of upto(n)) for (const c of upto(n)) for (const d of upto(n)) if (r !== s && c !== d) {
    const k = [S[r][c], S[r][d], S[s][c]].join();
    if ((m.get(k) ?? S[s][d]) !== S[s][d]) return false;
    m.set(k, S[s][d]);
  }
  return true;
};
// the torn table
assert(latin(X.FULL) && corners(X.FULL));
eq(X.solve(X.TORN), X.FULL);
assert(X.solve(X.TORN, false).flat().filter((x) => x < 0).length >= 15);
X.TORN.forEach((r, i) => r.forEach((x, j) => x >= 0 ? eq(x, X.FULL[i][j]) : X.corner(X.TORN, i, j) && eq(X.corner(X.TORN, i, j).letter, X.FULL[i][j])));
// every field may be 1; the square with five letters
for (const r of upto(6)) for (const c of upto(6)) eq(X.wrong(X.named(X.FULL, r, c)).length, 0);
assert(latin(X.FIVE) && !corners(X.FIVE));
for (const r of upto(5)) for (const c of upto(5)) assert(X.wrong(X.named(X.FIVE, r, c)).length > 0);
// how many squares with the first row and column in order, and how many obey
const count = (n) => {
  const S = upto(n).map((i) => upto(n).map((j) => (i ? (j ? -1 : i) : j)));
  let all = 0, good = 0;
  const go = (k) => {
    if (k === n * n) return all++, (good += corners(S)), undefined;
    const i = Math.floor(k / n), j = k % n;
    if (!i || !j) return go(k + 1);
    for (const v of upto(n)) if (!S[i].slice(0, j).includes(v) && !S.slice(0, i).some((r) => r[j] === v)) (S[i][j] = v), go(k + 1), (S[i][j] = -1);
  };
  go(0);
  return [all, good];
};
eq([4, 5, 6].map(count), [[4, 4], [56, 6], [9408, 80]]);
// division in the six shuffles, and the single law
{
  const P = X.TABLES.second, e = 0, inv = (x) => P[x].indexOf(0);
  const S3 = X.named(X.FULL, 0, 0), one = X.FULL[0][0], i3 = (x) => S3[x].indexOf(one);
  for (const [T, u, v] of [[P, e, inv], [S3, one, i3]]) {
    const d = (x, y) => T[x][v(y)];
    for (const x of upto(6)) for (const y of upto(6)) for (const z of upto(6)) {
      eq(d(x, x), u), eq(d(x, u), x), eq(d(d(x, z), d(y, z)), d(x, y)), eq(d(x, d(u, y)), T[x][y]);
      eq(d(x, d(d(d(d(x, x), y), z), d(d(d(x, x), x), z))), y);
    }
  }
}
// the test in the middle
const T = X.TABLES;
assert(Object.values(T).filter(latin).length === 2);
eq(upto(6).map((a) => X.middle(T.second, a).n), Array(6).fill(0));
eq(upto(6).filter((a) => !X.middle(T.first, a).n), [0, 1]), eq(upto(6).filter((a) => !X.middle(T.third, a).n), [0]);
eq(T.second.flat().filter((x, i) => x !== T.third.flat()[i]).length, 1);
eq(X.closed(T.second, [4]).size, 6);
// one lie: at most 4n wrong triples, and every middle but 1 finds it; all fields and all lies, for both groups with six elements
for (const P of [T.second, X.named(X.FULL, 0, 0)]) for (const p of upto(6)) for (const q of upto(6)) for (const w of upto(6)) if (w !== P[p][q]) {
  const e = P.findIndex((r) => r.every((x, i) => x === i)), Q = P.map((r, x) => r.map((v, y) => (x === p && y === q ? w : v)));
  assert(X.wrong(Q).length <= 24 && upto(6).every((a) => a === e || X.middle(Q, a).n > 0));
}
// three crowds find a mistake with a chance of at least 1/8: all crowds, first and third table
for (const P of [T.first, T.third]) {
  const mul = (A, B) => { let c = 0; for (const a of upto(6)) if ((A >> a) & 1) for (const b of upto(6)) if ((B >> b) & 1) c ^= 1 << P[a][b]; return c; };
  let n = 0;
  for (const A of upto(64)) for (const B of upto(64)) for (const C of upto(64)) n += mul(mul(A, B), C) !== mul(A, mul(B, C));
  assert(n / 64 ** 3 >= 1 / 8);
}
assert((7 / 8) ** 40 < 1 / 200);
// words
for (const _ of upto(3000)) {
  let w = [];
  for (const __ of upto(1 + any(9))) w = X.add(w, [1, 2, -1, -2][any(4)]);
  const s = X.shuffles(w), n = w.length;
  for (const l of [1, 2]) eq([...s[l].f].sort((a, b) => a - b), upto(n + 1));
  eq(X.apply(w, 0), upto(n + 1));
}
// the ring of rules among the shuffles of four cards, two and three letters
{
  const all = [];
  const go = (p) => (p.length === 4 ? all.push(p) : upto(4).forEach((x) => !p.includes(x) && go([...p, x])));
  go([]);
  const mul = (p, q) => q.map((x) => p[x]), inv = (p) => p.map((_, i) => p.indexOf(i)), ok = (a, b) => String(mul(mul(a, b), inv(a))) === String(mul(b, b));
  const next = all.map((a) => all.filter((b) => ok(a, b)));
  let two = 0, three = 0;
  all.forEach((a, i) => next[i].forEach((b) => { const j = all.indexOf(b); next[j].forEach((c) => { two += String(c) === String(a); three += next[all.indexOf(c)].includes(a); }); }));
  eq([two, three], [1, 1]);
  // the law for three cards
  const three3 = all.filter((p) => p[3] === 3), law = (l) => l.every((a) => l.every((b) => String(mul(mul(a, a), mul(b, b))) === String(mul(mul(b, b), mul(a, a)))));
  assert(law(three3) && !law(all));
}
for (const p of X.ODD) { const k = X.doubling(p).length; assert(2n ** BigInt(k) % BigInt(p) === 1n && k > 1 && k < p && X.primes(k).every((q) => q < p)); }
// the net
const P = X.PAIRS, J = X.joined;
eq(P.length, 10), eq(P.flatMap((p) => P.filter((q) => J(p, q))).length, 30);
for (const p of P) for (const q of P) if (p !== q) eq(P.filter((r) => J(p, r) && J(q, r)).length, J(p, q) ? 0 : 1);
{ // of all shuffles of five letters none is nothing when done twice and keeps no place
  const go = (t) => (t.length === 5 ? (upto(5).every((x) => t[t[x]] === x) && assert(P.some((p) => String(X.moved(t, p)) === String(p)))) : upto(5).forEach((x) => !t.includes(x) && go([...t, x])));
  go([]);
}
// the problems: diagonals, clocks with an even number of hours, corners of the cube
for (const n of [3, 5, 7, 9]) eq(new Set(upto(n).map((x) => (2 * x) % n)).size, n);
for (const n of [2, 4, 6, 8]) {
  let found = 0;
  const go = (r, cs, hs) => { if (r === n) return void found++; for (const c of upto(n)) if (!((cs >> c) & 1) && !((hs >> ((r + c) % n)) & 1)) go(r + 1, cs | (1 << c), hs | (1 << ((r + c) % n))); };
  go(0, 0, 0);
  eq(found, 0);
}
{
  const V = [1, -1].flatMap((x) => [1, -1].flatMap((y) => [1, -1].map((z) => [x, y, z])));
  const turn = [([x, y, z]) => [x, y, z], ([x, y, z]) => [-y, x, z], ([x, y, z]) => [-x, -y, z], ([x, y, z]) => [y, -x, z]], down = ([x, y, z]) => [x, y, -z], half = ([x, y, z]) => [x, -y, -z];
  const G = [V.map(([a, b, c]) => ([x, y, z]) => [a * x, b * y, c * z]), turn.flatMap((t) => [t, (v) => down(t(v))]), turn.flatMap((t) => [t, (v) => t(half(v))])];
  const key = (g) => V.map(g).join("|"), sig = [];
  for (const g of G) {
    const K = new Set(g.map(key));
    eq(K.size, 8);
    for (const a of g) for (const b of g) assert(K.has(key((v) => a(b(v)))));
    for (const v of V) eq(new Set(g.map((a) => String(a(v)))).size, 8);
    sig.push([g.filter((a) => key((v) => a(a(v))) === key((v) => v)).length, g.every((a) => g.every((b) => key((v) => a(b(v))) === key((v) => b(a(v)))))]);
  }
  eq(sig, [[8, true], [4, true], [6, false]]);
}
console.log("group-laws: right");

// the letter with only one place left in its row or column is the right one, in every state that the two rules give
{
  const G = X.TORN.map((r) => [...r]);
  assert(X.only(G, 4, 1)?.[0] === 0 && !X.corner(G, 4, 1));
  G.forEach((r, i) => r.forEach((x, j) => x < 0 && X.only(G, i, j) && assert(X.only(G, i, j)[0] === X.FULL[i][j])));
}
// with other names in the margins the rule of the corners does not give the law of the brackets: x - y modulo 3
{
  const m = (x, y) => (x - y + 3) % 3;
  assert(m(m(0, 0), 1) !== m(0, m(0, 1)));
}
