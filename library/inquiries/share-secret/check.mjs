// By numbers: what the pieces and the text say.
import assert from "node:assert/strict";
import * as X from "./math.js";
const range = (n) => Array.from({ length: n }, (_, i) => i);
const { mod, power, gcd, at } = X;
const choose = (n, k) => (k ? (choose(n - 1, k - 1) * n) / k : 1);
const some = (list, k) => (k === 0 ? [[]] : list.flatMap((x, i) => some(list.slice(i + 1), k - 1).map((r) => [x, ...r])));
const count = (list) => list.reduce((m, x) => m.set(String(x), (m.get(String(x)) ?? 0) + 1), new Map());

// sheets: both on each other let half of the light through where the picture is bright, and none where it is dark
{
  const m = X.mask(), a = X.cover(m, X.drawn.heart), b = X.cover(m, X.drawn.no);
  m.forEach((r, y) => r.forEach((k, x) => (assert.equal(k === a[y][x], !X.drawn.heart[y][x]), assert.equal(a[y][x] ^ b[y][x], X.drawn.heart[y][x] ^ X.drawn.no[y][x]))));
}
// salaries: what each colleague hears has the same chances for all salaries
for (const s of [[1, 2, 3], [0, 4, 4]]) for (const heard of [(k) => k + s[0], (k) => k + s[0] + s[1]]) assert.deepEqual([...count(range(13).map((k) => mod(heard(k), 13))).values()], range(13).map(() => 1));

// shares: k - 1 of them fit every secret in one way, k of them only one
for (const k of [2, 3]) for (const who of some([1, 2, 3, 4, 5], k)) {
  const c = range(k).map(() => X.any(11)), open = who.map((x) => [x, at(c, x)]);
  assert.deepEqual(X.fits(k, open).map((l) => l.length), range(11).map((s) => +(s === c[0])));
  assert(X.fits(k, open.slice(1)).every((l) => l.length === 1));
}
assert.deepEqual([1, 2, 3, 4, 5].map((x) => at([7, 2, 5], x)), [3, 9, 3, 7, 10]);
assert.equal(mod(5 * 9 - 5 * 3 + 10, 11), 7);
for (const f of [() => 1, (x) => x, (x) => x * x]) assert.equal(5 * f(2) - 5 * f(3) + f(5), f(0));

// seven cards
{
  const all = X.lines.map((l) => [...l].sort());
  for (const [a, b] of some(all, 2)) assert.equal(a.filter((x) => b.includes(x)).length, 1);
  for (const [a, b] of some(range(7), 2)) assert.equal(all.filter((l) => l.includes(a) && l.includes(b)).length, 1);
  // all drawings that Anna can make for a hand: each list of seven lines has the same chance for each hand on it
  const perms = (l) => (l.length ? l.flatMap((x, i) => perms([...l.slice(0, i), ...l.slice(i + 1)]).map((r) => [x, ...r])) : [[]]);
  const key = (on) => X.triples(on).map((t) => t.join("")).sort().join(" ");
  const ways = new Map();
  for (const on of perms([1, 2, 3, 4, 5, 6, 7])) for (const t of X.triples(on)) {
    const k = key(on);
    if (!ways.has(k)) ways.set(k, new Map());
    ways.get(k).set(t.join(""), (ways.get(k).get(t.join("")) ?? 0) + 1);
  }
  assert.equal(ways.size, 30);
  for (const m of ways.values()) assert(m.size === 7 && new Set(m.values()).size === 1);
  for (let i = 0; i < 200; i++) {
    const cards = X.mix([1, 2, 3, 4, 5, 6, 7]), anna = cards.slice(0, 3).sort(), ben = cards.slice(3, 6), clara = cards[6], said = X.triples(X.place(anna));
    assert.deepEqual(X.without(said, ben), [anna]);
    const left = X.without(said, [clara]);
    assert.equal(left.length, 4);
    for (const x of cards.slice(0, 6)) assert.equal(left.filter((t) => t.includes(x)).length, 2);
    assert.equal(mod(-(ben[0] + ben[1] + ben[2]) - (anna[0] + anna[1] + anna[2]), 7), clara % 7);
  }
  assert.deepEqual(some([1, 2, 3, 4, 5, 6], 3).filter((t) => (t[0] + t[1] + t[2]) % 7 === 1).map((t) => t.join("")), ["125", "134", "456"]);
  // no card is certain for Clara with the sum, whatever she has
  for (const c of range(7)) for (const s of range(7)) {
    const l = some(range(7).filter((x) => x !== c), 3).filter((t) => mod(t[0] + t[1] + t[2], 7) === s);
    for (const x of range(7)) if (x !== c) assert(l.some((t) => t.includes(x)) && l.some((t) => !t.includes(x)));
  }
}

// nothing from nothing: random conversations always leave rectangles
for (let i = 0; i < 50; i++) {
  const n = 8, talk = (a, b) => {
    let said = "";
    for (let j = 0; j < 4; j++) said += rule(j, j % 2 ? b : a, said);
    return said;
  };
  const memo = new Map(), rule = (j, x, said) => {
    const k = `${j} ${x} ${said}`;
    if (!memo.has(k)) memo.set(k, X.any(2));
    return memo.get(k);
  };
  for (const a of range(n)) for (const b of range(n)) for (const c of range(n)) for (const d of range(n)) if (talk(a, b) === talk(c, d)) assert.equal(talk(a, d), talk(a, b));
}

// powers
assert.deepEqual([power(2, 9, 29), power(2, 20, 29), power(23, 9, 29), power(19, 20, 29)], [19, 23, 7, 7]);
assert.deepEqual(range(9).map((i) => power(2, i + 1, 29)), [2, 4, 8, 16, 3, 6, 12, 24, 19]);
assert.equal(X.inverse(6, 29), 5);
assert.deepEqual(range(4).map((i) => mod(17 * 5 ** i, 29)), [17, 27, 19, 8]);
assert.equal(power(2, 21, 29), 17);
for (const p of [29, 101]) assert.equal(new Set(range(p - 1).map((i) => power(2, i, p))).size, p - 1);
assert(2 * 600 * Math.log2(10) < 4000);
for (const m of range(33)) assert.equal(power(power(m, 3, 33), 7, 33), m);
assert.equal(power(5, 3, 33), 26);
for (const m of range(33)) assert.equal(power(m, 3, 33) % 3, m % 3);
for (const x of [1, 27, 64, 90]) assert.equal((x * x) % 91, 1);
assert.deepEqual([26, 63, 89].map((x) => gcd(91, x)), [13, 7, 1]);
// the machine: for every root that it may answer, half of the choices split the number
for (const x of range(91)) if (gcd(x, 91) === 1) {
  const roots = range(91).filter((y) => (y * y - x * x) % 91 === 0);
  assert.equal(roots.length, 4);
  for (const y of roots) assert.equal(roots.filter((z) => [7, 13].includes(gcd(mod(z - y, 91), 91))).length, 2);
}
assert.equal(mod(power(4, 7, 33) * power(5, 7, 33), 33), power(20, 7, 33));
assert.equal(range(90).findIndex((i) => power(2, i + 1, 91) === 1) + 1, 12);
assert.equal(gcd(63, 91), 7);
assert.equal(gcd(8051, 10379), 97);
assert(83 * 97 === 8051 && 97 * 107 === 10379);

// the net
assert.equal(X.net.length, 15);
assert.equal(X.wrong(X.coloured), 0);
assert.equal(X.wrong(X.cheated), 1);
assert(Math.abs((14 / 15) ** 100 - 0.001) < 1e-4 && Math.abs((14 / 15) ** 200 - 1e-6) < 1e-7);
// rounds with an exponent, true and invented: the same chances
{
  const p = 29, g = 2, x = 11, y = power(g, x, p), real = [], made = [];
  for (const coin of [0, 1]) for (const r of range(28)) {
    real.push([power(g, r, p), coin, mod(r + coin * x, 28)]);
    made.push([coin ? mod(power(g, r, p) * X.inverse(y, p), p) : power(g, r, p), coin, r]);
  }
  assert.deepEqual([...count(real)].sort(), [...count(made)].sort());
  for (const [t, coin, v] of real) assert.equal(power(g, v, p), coin ? (t * y) % p : t);
}

// dinner: who has paid cannot be told by one who has not
{
  const heard = (paid, ab, bc, ca) => [ab ^ ca ^ (paid === 0), ab ^ bc ^ (paid === 1), bc ^ ca ^ (paid === 2)];
  for (const ab of [0, 1]) for (const ca of [0, 1]) {
    const by = (w) => [0, 1].map((bc) => heard(w, ab, bc, ca).join("")).sort();
    assert.deepEqual(by(1), by(2));
    for (const bc of [0, 1]) for (const w of [0, 1, 2, 3]) assert.equal(heard(w, ab, bc, ca).reduce((a, b) => a ^ b), +(w < 3));
  }
}
// locks
assert.equal(choose(11, 5), 462);
assert.equal(choose(10, 5), 252);
// five cards
{
  const turns = (r) => range(5).map((n) => X.cut(r, n).join("")).sort().join();
  assert.equal(X.lay(true, true).join(""), "chhhc");
  assert.deepEqual([[1, 0], [0, 1], [0, 0]].map((s) => X.lay(...s).join("")), ["chhch", "hchhc", "hchch"]);
  assert.equal(new Set([[1, 0], [0, 1], [0, 0]].map((s) => turns(X.lay(...s)))).size, 1);
  for (const s of [[1, 1], [1, 0], [0, 1], [0, 0]]) for (const n of range(5)) assert.equal(X.both(X.cut(X.lay(...s), n)), !!(s[0] && s[1]));
}
// the liar
{
  const said = [8, 3, 5, 10, 0], fit = [...X.polynomials(3)].filter((c) => said.filter((y, i) => at(c, i + 1) === y).length >= 4);
  assert.deepEqual(fit, [[4, 3, 1]]);
}
