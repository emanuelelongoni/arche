// By numbers: what the pieces and the text say.
import assert from "node:assert/strict";
import * as X from "./math.js";
const range = (n) => [...Array(n).keys()], word = (cells) => X.wordOf(X.rim(cells)), back = (w) => { const p = X.walk(w); return X.key(p[0]) === X.key(p.at(-1)); };
let seed = 11;
const rnd = () => (seed = (seed * 48271) % 2147483647) / 2147483647, int = (n) => Math.floor(n * rnd());

// chapter 1: counting, painting, rows, thirteen bars
for (const N of range(40).map((n) => n + 1)) {
  const T = X.tray(N), three = T.length % 3 === 0, colours = [0, 1, 2].map((c) => T.filter(([i, j]) => (i + j) % 3 === c).length), rows = T.reduce((s, [i]) => s + i, 0);
  assert.equal(three, N % 3 !== 1);
  if (three) assert(colours.every((c) => c === colours[0]));
  assert.equal(rows, ((N - 1) * N * (N + 1)) / 3);
  assert.equal(three && rows % 3 === 0, [0, 8].includes(N % 9));
}
for (const { cells } of X.place(X.BARS, 9)) {
  assert.equal(new Set(cells.map(([i, j]) => (i + j) % 3)).size, 3);
  assert.equal(cells.reduce((s, [i]) => s + i, 0) % 3, 0);
}
assert.equal(X.sayThirteen(new Set()), "13 bars lie there. Covered once: 33. Covered twice: 3. Free: 0.");
const all = new Set(X.place(X.BARS, 8).map((t) => t.cells.map(X.key).join("|")));
X.THIRTEEN.forEach((b) => assert(all.has(b.map(X.key).join("|"))));
const twice = X.tray(8).filter((c) => X.THIRTEEN.flat().filter((d) => X.key(d) === X.key(c)).length === 2);
assert(all.has(twice.map(X.key).join("|")));
for (const n of [2, 3, 5, 6, 8, 9]) assert.equal(X.cover(n, X.BARS), null);
// eleven bars have room on the tray with eight rows (twelve would fill it)
const eleven = [[4, 0, 1], [3, 1, 2], [5, 4, 2], [5, 1, 1], [6, 2, 0], [3, 0, 2], [2, 1, 2], [5, 5, 2], [0, 0, 1], [1, 1, 2], [7, 2, 0]].map(([i, j, s]) => X.at(X.BARS[s], [i, j]));
assert(eleven.length === 11 && new Set(eleven.flat().map(X.key)).size === 33 && eleven.every((b) => all.has(b.map(X.key).join("|"))));
// nine rows with sixteen bars, one of them taken away again: numbers are deceived there too
const plus9 = [[5, 1, 1], [8, 6, 0], [6, 2, 2], [4, 2, 0], [3, 0, 1], [5, 3, 0], [2, 1, 1], [6, 4, 0], [3, 2, 1], [5, 2, 1], [0, 0, 1], [8, 1, 0], [1, 1, 2], [6, 0, 1], [7, 5, 0], [6, 3, 2]].map(([i, j, s]) => X.at(X.BARS[s], [i, j])), minus9 = X.at(X.BARS[1], [4, 2]);
for (const c of X.tray(9)) assert.equal(plus9.flat().filter((d) => X.key(d) === X.key(c)).length - minus9.filter((d) => X.key(d) === X.key(c)).length, 1);

// chapter 2: the words
assert.equal(word([[0, 0]]), "abAB");
assert.deepEqual(X.BARS.map(word), ["aBaBabAbAbAB", "aaabAAAB", "abbbABBB"]);
for (const n of range(9).map((k) => k + 1)) assert.equal(word(X.tray(n)), "aB".repeat(n - 1) + "a" + "b".repeat(n) + "A".repeat(n) + "B");
// two rings of n cards with one common card
const rings = (n) => { const a = range(2 * n - 1), b = range(2 * n - 1); range(n).forEach((k) => (a[k] = (k + 1) % n)); const second = [0, ...range(n - 1).map((k) => n + k)]; second.forEach((c, k) => (b[c] = second[(k + 1) % n])); return { a, b }; };
const act = (g, w, x) => [...w].reduce((y, c) => (c === c.toLowerCase() ? g[c][y] : g[c.toLowerCase()].indexOf(y)), x), still = (g, w) => g.a.every((_, x) => act(g, w, x) === x);
const rect = (p, q) => "a".repeat(p) + "b".repeat(q) + "A".repeat(p) + "B".repeat(q);
for (const n of [2, 3, 4, 5]) for (const p of range(8)) for (const q of range(8)) assert.equal(still(rings(n), rect(p + 1, q + 1)), (p + 1) % n === 0 || (q + 1) % n === 0);
for (const w of range(25)) for (const h of range(25)) { const [W, H] = [10 * (w + 1), 10 * (h + 1)], e = X.mark(W, H); assert.equal(e.length, 5); assert.equal(e[4].wheel === 0, W % 100 === 0 || H % 100 === 0); }

// chapter 3: the second floor
for (const p of [[1, 0], [1, 1], [0, 1], [-3, 2], [4, -5]]) for (const c of "ab") {
  const q = X.step(p, c), [d, e] = [X.flat(p), X.flat(q)];
  assert(Math.abs(Math.hypot(d[0] - e[0], d[1] - e[1]) - 1) < 1e-9);
  assert.equal(X.key(X.step(q, X.inverse(c))), X.key(p));
  assert.equal(X.key(X.step(X.step(q, c), c)), X.key(p));
}
for (const w of ["aBaBaB", "BaBaBa", "AbAbAb"]) assert(back(w));
assert(!back("abAB"));
const about = (w) => X.counts(X.walk(w));
assert.deepEqual([about("aaa"), about("bbb"), Math.abs(about("aBaBaB").six), about("aBaBaB").a, about("aBaBaB").b], [{ a: -1, b: 0, six: 0 }, { a: 0, b: 1, six: 0 }, 1, 0, 0]);
assert.deepEqual(X.BARS.map((s) => X.gold(word(s))), [0, 0, 0]);
assert.deepEqual(X.CLOVERS.map((s) => X.gold(word(s))), [1, -1]);
assert.equal(word(X.CLOVERS[1]), "aabAbABB");
for (const k of range(5).map((x) => x + 1)) { assert.equal(X.gold(word(X.tray(3 * k))), k); assert.equal(X.gold(word(X.tray(3 * k - 1))), k); assert.equal(X.gold("Ba".repeat(3 * k) + "b".repeat(3 * k) + "A".repeat(3 * k)), k); }
for (const k of range(3)) assert(!back(word(X.tray(3 * k + 1))));
// the gold number does not depend on where one begins to read, nor on the corner of the floor
for (const s of [X.CLOVERS[0], X.tray(5)]) { const w = word(s); for (const i of range(w.length)) for (const p of [[1, 0], [1, 1], [0, 1]]) assert.equal(X.counts(X.walk(w.slice(i) + w.slice(0, i), p)).b, X.gold(w)); }
// it adds up: patches made of bars and clovers at random, as long as they have no holes
const simple = (cells) => { const r = X.rim(cells), have = new Set(cells.map(X.key)); let edges = 0; for (const c of cells) for (const [a, b] of [[0, 1], [1, 0], [1, 1], [0, -1], [-1, 0], [-1, -1]]) if (!have.has(X.key([c[0] + a, c[1] + b]))) edges += 1; return r.length - 1 === edges; };
let tried = 0;
while (tried < 300) {
  const tiles = [];
  for (let t = 0; t < 7; t += 1) { const s = int(5), c = X.at([...X.BARS, ...X.CLOVERS][s], [6 + int(5), 3 + int(4)]); if (tiles.every((u) => u.cells.every((d) => c.every((e) => X.key(d) !== X.key(e))))) tiles.push({ s, cells: c }); }
  const cells = tiles.flatMap((t) => t.cells);
  if (tiles.length < 3 || !simple(cells)) continue;
  assert.equal(X.gold(word(cells)), tiles.filter((t) => t.s === 3).length - tiles.filter((t) => t.s === 4).length);
  tried += 1;
}
// clovers alone
for (const N of range(12).map((n) => n + 1)) { const may = [0, 2, 9, 11].includes(N % 12); if (N < 9 || may) assert.equal(X.cover(N, X.CLOVERS) !== null, may && N % 3 !== 1); }
for (const N of range(60).map((n) => n + 1)) if (N % 3 !== 1) { const k = Math.ceil(N / 3); assert.equal(((N * (N + 1)) / 6 - k) % 2 === 0, [0, 2, 9, 11].includes(N % 12)); }
// the fillings with clovers alone that the piece shows, and the block that leads from N to N + 12 rows
for (const [n, up, down] of [[2, 1, 0], [9, 9, 6], [11, 13, 9], [12, 15, 11]]) {
  const c = X.clovers(n);
  assert.equal(new Set(c.flatMap((t) => t.cells).map(X.key)).size, (n * (n + 1)) / 2);
  assert.equal(c.length * 3, (n * (n + 1)) / 2);
  for (const t of c) assert.deepEqual(X.placed(t.what, t.place)[0], t.cells);
  assert.deepEqual([up, down], [c.filter((t) => t.what === "up").length, c.filter((t) => t.what === "head").length]);
}
assert.equal(X.clovers(8), null);
for (const [r, s] of [[2, 3], [3, 2]]) assert(X.cover(0, X.CLOVERS, range(r).flatMap((i) => range(s).map((j) => [i, j]))));
for (const N of [2, 9, 11, 12]) { // twelve rows, the block, and a tray that begins at the cell (12, 12)
  const parts = [X.tray(12), range(N).flatMap((i) => range(12).map((j) => [12 + i, j])), X.at(X.tray(N), [12, 12])];
  assert.deepEqual(new Set(parts.flat().map(X.key)), new Set(X.tray(N + 12).map(X.key)));
}
{ // five rows can be filled with bars and clovers in thirty ways
  const T = X.tray(5), used = new Set(), have = new Set(T.map(X.key));
  const ways = () => { const c = T.find((d) => !used.has(X.key(d))); if (!c) return 1; let n = 0; for (const s of [...X.BARS, ...X.CLOVERS]) { const t = X.at(s, c).map(X.key); if (t.every((k) => have.has(k) && !used.has(k))) { t.forEach((k) => used.add(k)); n += ways(); t.forEach((k) => used.delete(k)); } } return n; };
  assert.equal(ways(), 30);
}
// the least number of clovers is reached: k of them, all upright
const few = { 2: [[0, 0]], 3: [[0, 0]], 5: [[0, 0], [2, 2]], 6: [[4, 3], [0, 0]], 8: [[5, 1], [0, 0], [6, 3]], 9: [[7, 0], [5, 2], [7, 5]], 11: [[1, 0], [7, 4], [9, 6], [6, 6]], 12: [[6, 6], [10, 8], [4, 4], [9, 0]] };
for (const [n, l] of Object.entries(few)) { const up = l.flatMap((c) => X.at(X.CLOVERS[0], c)).map(X.key), rest = X.tray(+n).filter((c) => !up.includes(X.key(c))); assert.equal(l.length, Math.ceil(n / 3)); assert(rest.length === 0 || X.cover(+n, X.BARS, rest)); }

// chapter 4 and 5: costs. A search over words finds the least number of exchanges.
const exchanges = (w0) => { let now = new Set([X.reduce(w0)]); const seen = new Set(now); for (let n = 0; ; n += 1) { if (now.has("")) return n; const next = new Set(); for (const w of now) for (let i = 0; i + 1 < w.length; i += 1) if (w[i].toLowerCase() !== w[i + 1].toLowerCase()) { const v = X.swap(w, i); if (!seen.has(v)) { seen.add(v); next.add(v); } } now = next; } };
for (const w of X.SWAPS) { assert.deepEqual(X.board(w).at(-1), [0, 0]); assert.equal(X.reduce(w), w); assert.equal(exchanges(w), X.least(w)); }
assert(new Set(X.SWAPS.map(X.least)).size > 1);
for (const n of [1, 2, 3]) assert.equal(X.least(rect(n, n)), n * n);
assert.equal(X.least(rect(3, 2)), 6);
{ const w = "abABaabABAbaaBAA"; assert(X.reduce(w) === w && X.key(X.board(w).at(-1)) === "0,0"); assert.equal(X.least(w), 0); } // only a lower bound
// halving: exact fractions as pairs x·2^k + d with BigInt
const maps = (w) => { let c = [1n, 0], d = [0n, 0]; const add = ([p, k], s) => [p + s * 2n ** BigInt(k), k]; for (const x of w) { if (x === "a") d = add(d, 1n); if (x === "A") d = add(d, -1n); if (x === "t") { c = [c[0], c[1] + 1]; d = [d[0], d[1] + 1]; } if (x === "T") { c = [2n * c[0], c[1]]; d = [2n * d[0], d[1]]; } } return { c, d }; };
const adds = (w) => { const { c, d } = maps(w); assert.equal(c[0], 2n ** BigInt(c[1])); return Number(d[0]) / 2 ** d[1]; };
const t = (n) => "t".repeat(n), T = (n) => "T".repeat(n);
for (const n of range(8).map((k) => k + 1)) {
  const w = t(n) + "a" + T(n) + "a" + t(n) + "A" + T(n) + "A";
  assert.equal(w.length, 4 * n + 4); assert.equal(adds(w), 0);
  for (const j of range(n).map((k) => k + 1)) { assert.equal(adds(t(n - j) + "a" + T(n - j)), 2 ** (n - j)); assert.equal(adds(t(n - j) + "a" + T(n) + "a" + t(n) + "A" + T(n - j)), 2 ** -j); assert.equal(adds(T(j) + "a" + t(j)), 2 ** -j); }
}
assert.equal(adds("taT"), 2); assert.equal(2 * (2 ** 20 - 1), 2097150); assert.equal(4 * 20 + 4, 84);
assert.equal(X.sayStreets(3), "The rim has 16 letters. The floor has 14 tiles in 6 streets. The longest street has 4.");

// chapter 6: the rule of eight
{
  const next = new Map(), link = (p, q) => { next.set(p, [...(next.get(p) ?? []), q]); next.set(q, [...(next.get(q) ?? []), p]); }, ends = (c) => { const l = c.toLowerCase(); return c === l ? [`${l}0`, `${l}1`] : [`${l}1`, `${l}0`]; };
  range(8).forEach((k) => link(ends(X.RULE[k])[1], ends(X.RULE[(k + 1) % 8])[0]));
  const ring = ["a1"]; let last = null;
  do { const at = ring.at(-1), to = next.get(at).find((x) => x !== last); last = at; ring.push(to); } while (ring.at(-1) !== "a1");
  assert.equal(ring.length, 9);
  assert.deepEqual([ring.slice(0, 8), [ring[0], ...ring.slice(1, 8).reverse()]].map((r) => r.join()).filter((r) => r === "a1,b0,c0,d1,c1,d0,a0,b1").length, 1);
}
const turned = [X.RULE, X.inverse(X.RULE)].flatMap((r) => range(8).map((k) => r.slice(k) + r.slice(0, k)));
const longest = (w) => Math.max(...range(w.length).map((i) => X.run(w, i).n));
for (let n = 0; n < 4000; n += 1) {
  let w = turned[int(16)];
  for (let m = int(7); m > 0; m -= 1) { const i = int(w.length + 1); w = w.slice(0, i) + turned[int(16)] + w.slice(i); }
  w = X.reduce(w);
  if (w) { assert(longest(w) >= 6, w); let used = 0; const L = w.length; while (w) { const i = range(w.length).find((k) => X.run(w, k).n >= 6); w = X.shorten(w, i); used += 1; } assert(used <= L / 4); }
}
range(8).forEach((j) => { assert(turned.slice(0, 8).includes(X.petal(j))); assert.equal(X.petal(j).at(-1), X.arrives(j)); });
assert.equal(new Set(range(8).map(X.petal)).size, 8);
assert.equal(X.MIRROR[0], X.RULE); assert(X.MIRROR[1][0] === "A" && turned.slice(8).includes(X.MIRROR[1]));
assert.equal(X.reduce(X.MIRROR[0].slice(1) + X.MIRROR[1].slice(1)), ""); assert.equal(40 * 3 + 8 * 2, 16 * 8 + 8);
{ // the words of the piece: any order of presses ends well for the first, and the two others are stuck
  const end = (w) => { const s = range(w.length).filter((i) => X.run(w, i).n >= 5); return s.length ? new Set(s.flatMap((i) => [...end(X.shorten(w, i))])) : new Set([w]); };
  assert.deepEqual([...end(X.WORDS.one)], [""]);
  assert(range(20).filter((i) => X.run(X.WORDS.one, i).n < 5).length > 5);
  for (const k of ["two", "three"]) assert(longest(X.WORDS[k]) < 5 && X.reduce(X.WORDS[k]) === X.WORDS[k]);
}
{ const w = "aabbAABB", r = "abABabAB", R = "baBAbaBA"; for (const i of range(6)) assert(!r.includes(w.slice(i, i + 3)) && !R.includes(w.slice(i, i + 3))); }

// chapter 7: one free cell
// (thirteen rows take some minutes: see notes.md)
for (const n of [4, 7, 10]) { const free = X.tray(n).filter((h) => X.cover(n, X.BARS, X.tray(n).filter((c) => X.key(c) !== X.key(h)))); assert.deepEqual(free, [[(2 * (n - 1)) / 3, (n - 1) / 3]]); }
{ // only the middle: the steps of the proof
  const kinds = [[1, 0], [1, 1], [0, 1]], x = (w, p) => { const l = X.walk(w, p); return X.flat(l.at(-1))[0] - X.flat(p)[0]; }, near = (p, q) => assert(Math.abs(p - q) < 1e-9);
  for (const c of "ab") assert.deepEqual(kinds.map((p) => x(c, p)).sort(), [-1, 0.5, 0.5]);
  for (const w of ["A", "B", "ab", "ba"]) assert(kinds.every((p) => x(w, p) <= 1));
  for (const p of kinds) { assert.deepEqual(X.walk("aBaBA", p).at(-1), X.walk("ba", p).at(-1)); assert.deepEqual(X.walk("bAbAB", p).at(-1), X.walk("ab", p).at(-1)); }
  range(7).forEach((j) => near(x("aB".repeat(j), [1, 0]), j % 3 ? 1.5 : 0));
  const down = X.flat(X.walk("abAB").at(-1)); near(down[0], 1); near(down[1], 2 * Math.sqrt(3)); // straight down from (1, 0)
  for (const s of X.BARS) assert.deepEqual(about(word(s)), { a: 0, b: 0, six: 0 });
  assert.deepEqual([about("AAA").a, about("bbb").b, about("aBaBaB").six], [1, 1, 1]);
  for (const k of [1, 2, 3]) {
    const n = 3 * k + 1, W = word(X.tray(n)), t = X.cover(n, X.BARS, X.tray(n).filter((c) => X.key(c) !== X.key([2 * k, k]))), of = new Map(t.flatMap((b, i) => b.map((c) => [X.key(c), i])));
    const same = (c, d) => of.has(X.key(c)) && of.get(X.key(c)) === of.get(X.key(d));
    let c = [2 * k, k], way = "";
    while (c[0] < n - 1) {
      const [i, j] = c, l = [i + 1, j], r = [i + 1, j + 1], u = [i + 2, j + 1];
      if (!same(l, r)) { const left = !same(l, u); assert(left || !same(r, u)); way += left ? "A" : "B"; c = left ? l : r; }
      else if (same(r, [i + 1, j + 2])) { way += "aBaBA"; c = [i + 1, j + 2]; }
      else { assert(same(l, [i + 1, j - 1])); way += "bAbAB"; c = [i + 1, j - 1]; }
    }
    const P = X.reduce("aB".repeat(c[1]) + X.inverse(way)); // from the corner o to the free cell
    near(x(P, [1, 0]), -k);
    assert.deepEqual(about(W + P + X.inverse("abAB") + X.inverse(P)), { a: 0, b: 0, six: 0 });
    const T = X.tray(n), free = new Set(T.map(X.key)); free.delete(X.key([2 * k, k]));
    const ways = () => { const d = T.find((e) => free.has(X.key(e))); if (!d) return 1; let m = 0; for (const s of X.BARS) { const b = X.at(s, d).map(X.key); if (b.every((e) => free.has(e))) { b.forEach((e) => free.delete(e)); m += ways(); b.forEach((e) => free.add(e)); } } return m; };
    assert.equal(ways(), 2 ** k);
  }
}
{ // with borrowed bars the cell at the tip can stay free on ten rows
  const list = [[4, 0, 1, 1], [4, 3, 2, 1], [3, 1, 1, 1], [5, 4, 1, 1], [8, 3, 0, 1], [8, 6, 0, 1], [1, 0, 1, 1], [6, 2, 1, 1], [5, 3, 1, 1], [9, 1, 0, 1], [9, 7, 0, 1], [9, 4, 0, 1], [2, 1, 2, 1], [6, 1, 1, 1], [7, 0, 1, 1], [3, 2, 1, 1], [3, 2, 2, -1], [4, 4, 2, 1], [1, 1, 2, 1], [7, 5, 0, 1]], sum = new Map();
  for (const [i, j, s, m] of list) for (const c of X.at(X.BARS[s], [i, j])) sum.set(X.key(c), (sum.get(X.key(c)) ?? 0) + m);
  for (const c of X.tray(10)) assert.equal(sum.get(X.key(c)) ?? 0, X.key(c) === "0,0" ? 0 : 1);
}
// problems
const flat = (p, q) => ["aabbbAABBB", "aaabbAAABB"].every((w) => [2, 3].every((n) => still(rings(n), w))) && [2, 3].every((n) => still(rings(n), rect(p, q)));
for (const p of range(9)) for (const q of range(9)) if (p && q) {
  const may = (p % 2 === 0 || q % 2 === 0) && (p % 3 === 0 || q % 3 === 0) && p > 1 && q > 1, S = range(p).flatMap((x) => range(q).map((y) => [x, y]));
  const shape = (a, b) => range(a).flatMap((x) => range(b).map((y) => [x, y]));
  assert.equal(flat(p, q), (p % 2 === 0 || q % 2 === 0) && (p % 3 === 0 || q % 3 === 0));
  assert.equal(X.cover(0, [shape(2, 3), shape(3, 2)], S) !== null, may);
}

// the ring of three times three squares: one tile alone has an effect
{ const A = [1, 0, 2], B = [0, 2, 1], e = [0, 1, 2], then = (...l) => e.map((x) => l.reduce((y, m) => m[y], x)), right = (x) => (x === 2 ? A : e), up = (y) => (y === 2 ? B : e); // both are their own reverse
  const loud = range(3).flatMap((x) => range(3).map((y) => [x, y])).filter(([x, y]) => then(right(x), up(y), right(x), up(y)).join() !== e.join());
  assert.deepEqual(loud, [[2, 2]]); }

// what the pieces can say
assert.equal(X.sayTray(5, [], "", "bars"), "0 bars. 15 cells free.");
let state = []; const all4 = X.cover(4, X.BARS, X.tray(4).filter((c) => X.key(c) !== "2,1"));
for (const b of all4) { const m = b[1]; for (let k = 0; k < 4 && !state.some((s) => X.key(s.cells[0]) === X.key(b[0]) && X.key(s.cells[2]) === X.key(b[2])); k += 1) state = X.pressCell("bar", m, 4, state).tiles; }
assert.equal(X.sayTray(4, state, "laid", "middle"), "3 bars, and one cell is free. It is the middle one.");
console.log("presentations: the numbers of the text and the pieces are right");
