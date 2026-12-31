// Tests by numbers of what the text and the pieces of "Look-alikes" say.
import assert from "node:assert/strict";
import * as X from "./math.js";
const range = (n) => Array.from({ length: n }, (_, i) => i), same = (a, b, m) => assert.deepEqual(a, b, m), near = (a, b, e = 1e-6) => assert(Math.abs(a - b) < e, `${a} ${b}`);
/** All partitions of n places as lists of class numbers. */
const partitions = (n) => (n ? partitions(n - 1).flatMap((c) => range(Math.max(-1, ...c) + 2).map((k) => [...c, k])) : [[]]);

// lamps
same(X.product(X.lamps, [2, 5]), [0, 0, 0, 10, 0]);
for (const f of [[], [2], [5], [7], [2, 5], [2, 7], [5, 7], [2, 5, 7]]) { const q = X.product(X.lamps, f); assert.equal(q[0], q[1]), assert.equal(q[2], q[4]); }
same([3, 4, 5, 6].map((n) => partitions(n).length), [5, 15, 52, 203]);
// worlds modulo 2 and 3 on three places, by force: sets with the constants, closed under sums and products
for (const q of [2, 3]) {
  const n = 3, all = range(q ** n).map((c) => range(n).map((i) => Math.floor(c / q ** i) % q)), code = (f) => f.reduce((s, x, i) => s + x * q ** i, 0), found = new Set();
  for (const a of all) for (const b of all) for (const c of all) {
    const w = new Set([code([1, 1, 1]), code(a), code(b), code(c)]);
    for (let go = true; go; ) { go = false; for (const u of [...w]) for (const v of [...w]) for (const r of [all[u].map((x, i) => (x + all[v][i]) % q), all[u].map((x, i) => (x * all[v][i]) % q)]) if (!w.has(code(r))) w.add(code(r)), (go = true); }
    found.add([...w].sort((x, y) => x - y).join());
  }
  assert.equal(found.size, 5);
}
// chords
const chord = (...l) => range(12).map((i) => +l.includes(i)), all = range(4096).map((c) => range(12).map((i) => (c >> i) & 1));
assert.equal(all.filter((p) => X.period(p) < 12).length, 76);
assert.equal(X.period(chord(0, 1, 3, 4, 6, 7, 9, 10)), 3), assert.equal(X.period(chord(0, 4, 8)), 4), assert.equal(X.period(chord(0, 4, 7)), 12);
same(range(12).filter((i) => chord(0, 4, 7)[i] && X.shifted(chord(0, 4, 7), 7)[i]), [7]);
same(X.shifted(chord(0, 4, 7), 7), chord(7, 11, 2)), same(X.shifted(chord(0, 4, 7), 1), chord(1, 5, 8)), same(X.shifted(chord(0, 4, 7), 2), chord(2, 6, 9));
for (const p of all) { let c = range(12).map(() => ""); for (const k of range(12)) c = c.map((s, i) => s + X.shifted(p, k)[i]); assert.equal(new Set(c).size, X.period(p)); }
assert(!range(11).some((k) => { const p = chord(0, 4, 8), q = X.shifted(p, k + 1); return range(12).filter((i) => p[i] && q[i]).length === 1; }));
// √2 and √5
{ const a = Math.SQRT2 + Math.sqrt(5); near((a ** 3 - 11 * a) / 6, Math.SQRT2), near(a ** 3 - 17 * a, -6 * Math.sqrt(5)), near(a ** 4 - 14 * a * a + 9, 0), near(a * a, 7 + 2 * Math.sqrt(10)); }
for (const a of range(343 * 7).map((i) => range(4).map((j) => (Math.floor(i / 7 ** j) % 7) - 3))) { const s = X.sizes(X.classes(X.fourValues(a))); assert(new Set(s).size === 1 && [1, 2, 4].includes(s.length)); }
// respected partitions are the cosets of subgroups: 3 for a cyclic group with 4 elements is counted by hand here
const counts = X.groups.map((g) => {
  const n = g.names.length;
  assert.equal(new Set(g.names).size, n);
  if (n > 6) { const seen = new Set([X.spread(g, []).join()]); for (let go = true, list = [[]]; go; ) { go = false; const next = []; for (const p of list) for (const b of range(n)) { const q = [...p, [0, b]], k = X.spread(g, q).join(); if (!seen.has(k)) seen.add(k), next.push(q), (go = true); } list = next; } return seen.size; }
  const good = partitions(n).filter((c) => range(n).every((r) => range(n).every((a) => range(a).every((b) => c[a] !== c[b] || c[g.times[r][a]] === c[g.times[r][b]]))));
  for (const c of good) assert.equal(new Set(X.sizes(c)).size, 1);
  const reached = new Set(good.map((c) => X.spread(g, range(n).flatMap((a) => range(a).filter((b) => c[a] === c[b]).map((b) => [a, b]))).join()));
  assert.equal(reached.size, good.length);
  return good.length;
});
same(counts, [4, 6, 5, 10]);
same(X.groups.map((g) => g.names.length), [6, 6, 4, 8]);
// six values
for (const c of range(343).map((i) => range(3).map((j) => (Math.floor(i / 7 ** j) % 7) - 3))) { const s = X.sizes(X.classes(X.sixValues(c), X.close)); assert(new Set(s).size === 1 && [1, 2, 3, 6].includes(s.length)); }
same([[0, 0, 0], [0, 0, 1], [1, 0, 0], [1, 0, 1]].map((c) => X.sizes(X.classes(X.sixValues(c), X.close)).length), [1, 2, 3, 6]);
// six values: no dot covers another one, and each count stands next to its own dot and apart from all others
for (const c of range(343).map((i) => range(3).map((j) => (Math.floor(i / 7 ** j) % 7) - 3))) {
  const v = X.sixValues(c), k = X.classes(v, X.close), u = 175 / Math.max(3, ...v.map((p) => Math.hypot(...p))), p = X.sizes(k).map((_, i) => v[k.indexOf(i)].map((x) => u * x)), { r, at, beside } = X.marks(p), gap = (a, b) => Math.hypot(a[0] - b[0], a[1] - b[1]);
  assert(r > 5);
  p.forEach((a, i) => p.forEach((b, j) => { if (i !== j) { assert(gap(a, b) >= 2 * r); if (beside) assert(gap(at[i], b) > r + 8 && gap(at[i], at[j]) > 15 && gap(at[i], a) < gap(at[i], b), `${c}: ${gap(at[i], b) - r} ${gap(at[i], at[j])}`); } }));
}
// roots: which h divide them
for (const e of X.equations) for (const z of X.roots(e.f)) assert(Math.hypot(...X.at(e.f, z)) < 1e-6);
const ways = (e, n) => range(41).map((i) => i - 20).filter((w) => X.sizes(X.grouped(e.f, n, w)).length < e.f.length - 1);
same(ways(X.equations[0], 2), [1]);
same(ways(X.equations[1], 2), [0]), same(ways(X.equations[1], 3), [-17, -11]);
same([ways(X.equations[2], 2), ways(X.equations[2], 3)], [[], []]);
same([ways(X.equations[3], 2), ways(X.equations[3], 3)], [[0], [0]]);
same([X.sizes(X.grouped(X.equations[3].f, 2, 0)), X.sizes(X.grouped(X.equations[3].f, 3, 0))], [[2, 2, 2], [3, 3]]);
// (x² + x)² − 3(x² + x) + 1
for (const x of [0, 1, 2, -3]) { const y = x * x + x; assert.equal(y * y - 3 * y + 1, x ** 4 + 2 * x ** 3 - 2 * x * x - 3 * x + 1); }
// the cosine
for (const g of X.goals.slice(0, 2)) assert(X.error(g.f, X.cosines(g.f, 40)) < 0.05 && X.error(g.f, X.cosines(g.f, 5)) > X.error(g.f, X.cosines(g.f, 40)));
near(X.error(X.goals[2].f, X.cosines(X.goals[2].f, 40)), 1, 1e-4);
// likeness from both sides: the classes are those of normal subgroups
same([[0, 3], [0, 1]].map((q) => X.sizes(X.spread(X.groups[1], [q], true))), [[6], [3, 3]]);
same([[0, 3], [0, 1]].map((q) => X.sizes(X.spread(X.groups[1], [q]))), [[2, 2, 2], [3, 3]]);
for (const g of X.groups) for (const b of range(g.names.length)) { const c = X.spread(g, [[0, b]], true), n = g.names.length; for (const r of range(n)) for (const x of range(n)) for (const y of range(n)) if (c[x] === c[y]) assert(c[g.times[r][x]] === c[g.times[r][y]] && c[g.times[x][r]] === c[g.times[y][r]]); }
assert.equal(partitions(8).length, 4140);
// the ten sums of two roots of x^5 - x - 1
{
  const r = X.roots([-1, -1, 0, 0, 0, 1]), f = [-1, 4, -4, 0, 0, 11, 3, 0, 0, 0, 1], sums = range(5).flatMap((i) => range(i).map((j) => [r[i][0] + r[j][0], r[i][1] + r[j][1]]));
  for (const z of sums) assert(Math.hypot(...X.at(f, z)) < 1e-6);
  assert.equal(X.sizes(X.classes(sums, X.close)).length, 10);
}
console.log("galois: all numbers agree");
