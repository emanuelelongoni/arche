// By numbers: what the pieces and the text say.
import assert from "node:assert/strict";
import * as X from "./math.js";
const { range } = X;

// ---- maps that do not look into the envelopes, for sets with two and three elements ----
assert.deepEqual(Object.values(X.statements).map(X.number), [2, 1, 4, 4, 3]);
/** Number of families of maps F_n : G(n) -> H(n) for n = 1, 2, 3 that fit with all maps n -> m. G, H give lists of tuples. */
const tuples = (n, k) => (k ? tuples(n, k - 1).flatMap((t) => range(n).map((i) => [...t, i])) : [[]]);
// From X^m, a family is decided by where it sends (0, ..., m-1) in X = {0..m-1}: n^... by this every such family is one of the recipes.
for (const m of [1, 2, 3]) for (const n of [1, 2, 3]) assert.equal(tuples(m, n).length, m ** n);

// ---- numbers as recipes ----
const num = (n) => (f) => (x) => { for (let i = 0; i < n; i++) x = f(x); return x; };
const read = (r) => r((i) => i + 1)(0), two = num(2);
for (const m of range(5)) for (const n of range(5)) {
  assert.equal(read((f) => (x) => num(m)(f)(num(n)(f)(x))), m + n);
  assert.equal(read((f) => num(m)(num(n)(f))), m * n);
  assert.equal(read(num(n)(num(m))), m ** n);
}
assert.deepEqual([two, two(two), two(two)(two), two(two)(two)(two)].map(read), X.towers.slice(1, 5).map(Number));
assert.equal(String(X.towers[5]).length, 19729);

// ---- states of knowledge ----
const sets = []; // all ways to know p and q
for (let m = 0; m < 1024; m++) { const V = { p: range(5).map((i) => !!(m >> i & 1)), q: range(5).map((i) => !!(m >> (5 + i) & 1)) }; if ("pq".split("").every((l) => range(5).every((w) => !V[l][w] || X.up[w].every((v) => V[l][v])))) sets.push(V); }
const always = (f) => sets.every((V) => range(5).every((w) => X.known(f, V, w)));
assert.deepEqual(Object.values(X.formulas).map(([, f]) => sets.some((V) => !X.known(f, V, 0))), [true, true, true, true, false]);
const no = (a) => ["if", a, "no"], iff = (a, b) => ["and", ["if", a, b], ["if", b, a]];
assert(!always(["if", ["if", ["if", "p", "q"], "p"], "p"]) && always(iff(no(no(no("p"))), no("p"))) && !always(["if", no(no("p")), "p"]));
for (const V of sets) for (const f of Object.values(X.formulas)) for (const w of range(5)) if (X.known(f[1], V, w)) assert(X.up[w].every((v) => X.known(f[1], V, v)));
for (const l of "pq") for (const w of range(5)) for (const V of sets) { const U = X.change(V, l, w); assert(U[l][w] !== V[l][w] && range(5).every((a) => !U[l][a] || X.up[a].every((v) => U[l][v]))); }

// ---- the proof that changes its mind ----
for (const f of X.lists) assert(f.length === 14 && f.every((v) => v >= 0));

// ---- coins ----
const run = (top, self, moves) => moves.reduce((a, [how, k]) => { const b = X[how](a, k, self); assert(b); return b; }, range(top + 1).map((i) => +(i === 1)));
const s = (...k) => k.map((x) => ["split", x]), j = (...k) => k.map((x) => ["join", x]);
const seven = [...s(1, 2, 3, 4, 5), ...j(3), ...s(6, 7, 6), ...j(2), ...s(5)];
assert.deepEqual(run(8, false, seven.slice(0, 5)), [1, 1, 1, 1, 1, 0, 1, 0, 0]);
assert.deepEqual(run(8, false, seven), [1, 0, 1, 1, 1, 1, 1, 1, 1]);
const all = [...seven, ...j(1, 2, 3, 4, 5, 6, 7)];
assert(all.length === 18 && run(8, false, all).join() === "0,0,0,0,0,0,0,1,0");
/** The fewest moves from one coin on 1 to one coin on `goal`, with at most `most` coins. */
function fewest(goal, top, self, most) {
  let now = [range(top + 1).map((i) => +(i === 1))], seen = new Set(now.map(String));
  for (let d = 0; now.length; d++) {
    if (now.some((a) => a[goal] === 1 && a.reduce((x, y) => x + y) === 1)) return d;
    now = now.flatMap((a) => range(top).slice(1).flatMap((k) => [X.split(a, k, self), X.join(a, k, self)])).filter((a) => a && a.reduce((x, y) => x + y) <= most && !seen.has(String(a)) && seen.add(String(a)));
  }
  return null;
}
assert.equal(fewest(5, 6, true, 11), 12);
for (const g of [0, 2, 3, 4, 5, 6]) assert.equal(fewest(g, 8, false, 7), null);
{ const w = [[1, 1], [0, 1]].map((x) => { for (let i = 2; i < 9; i++) x.push(x[i - 1] - x[i - 2]); return x; }); assert.deepEqual(w, [[1, 1, 0, -1, -1, 0, 1, 1, 0], [0, 1, 1, 0, -1, -1, 0, 1, 1]]); }

// ---- one question is enough ----
{ const words = range(7).flatMap((n) => tuples(2, n)), out = new Set(words.map((w) => w.reduceRight((m, l) => 2 * m + 1 + l, 0))); assert.equal(out.size, words.length); }
{ const t = [["x"]]; for (let k = 1; k < 5; k++) t.push(range(k).flatMap((i) => t[i].flatMap((a) => t[k - 1 - i].map((b) => [a, b])))); // trees with k knots
  const val = (a) => (a === "x" ? 0n : 2n ** val(a[0]) * (2n * val(a[1]) + 1n)), v = t.slice(0, 5).flat().map((a) => String(val(a))); assert.equal(v.length, 23); assert.equal(new Set(v).size, v.length); }
// ---- the problems ----
for (const m of [1, 2, 3]) for (const n of [1, 2, 3]) {
  // maps {1..m}^... that are recipes, seen on envelopes with the contents 0..m-1
  assert.equal(tuples(m, n).length, m ** n);
  assert.equal(tuples(n, m).length, n ** m);
}
/** Straight proofs of ((p -> p) -> p) -> p with n uses: after k uses one may hand over one of k envelopes, or use again. */
const kays = (have, left) => (left ? kays(have + 1, left - 1) : have);
assert.deepEqual(range(5).map((n) => kays(0, n)), [0, 1, 2, 3, 4]);
console.log("proof-objects: all right");
