// By numbers: what the pieces and the text say.
import assert from "node:assert/strict";
import fs from "node:fs";
import * as X from "./math.js";
const text = fs.readFileSync(new URL("./text.md", import.meta.url), "utf8");
const says = (s) => assert(text.includes(s), `the text no longer says: ${s}`);
const range = (n) => Array.from({ length: n }, (_, i) => i);
const chance = X.dice(4711), any = (n) => Math.floor(chance() * n);
const invitations = (n) => range(2 ** n).map((v) => Object.fromEntries(range(n).map((i) => [i + 1, !!((v >> i) & 1)])));

// ---- dominoes ----
const isRow = (row, box) => {
  for (let i = 1; i < row.length; i++) assert.equal(row[i - 1][1], row[i][0]);
  const sort = (b) => b.map((d) => [...d].sort().join("|")).sort().join();
  assert.equal(sort(row), sort(box));
};
/** Is there a row? By trying. */
const tryRow = (box) => {
  const go = (x, left) => !left.length || left.some((d, i) => d.includes(x) && go(d[0] === x ? d[1] : d[0], left.filter((_, j) => j !== i)));
  return [...new Set(box.flat())].some((x) => go(x, box));
};
isRow(X.layAll(X.boxes.one), X.boxes.one);
assert.equal(X.odd(X.boxes.two).length, 4);
assert(X.odd(X.boxes.three).length <= 2 && !X.hangs(X.boxes.three));
for (const k of ["two", "three"]) assert(!tryRow(X.boxes[k]));
for (let run = 0; run < 3000; run++) {
  const box = range(1 + any(7)).map(() => [any(5), any(5)]), row = X.layAll(box);
  assert.equal(!!row, tryRow(box));
  if (row) isRow(row, box);
}
const full = (m) => range(m + 1).flatMap((i) => range(i + 1).map((j) => [j, i]));
assert.equal(full(6).length, 28);
assert.equal(full(9).length, 55);
isRow(X.layAll(full(6)), full(6));
assert(Object.values(X.halves(full(6))).every((n) => n === 8) && Object.values(X.halves(full(9))).every((n) => n === 11));
assert(!tryRow([[1, 2], [1, 3], [1, 4]]));
// the word in pieces
{
  const word = "MISSISSIPPI", cut = range(word.length - 2).map((i) => word.slice(i, i + 3)).sort();
  assert.deepEqual([...text.match(/^\$\$(\\text\{IPP\}.*)\$\$$/m)[1].matchAll(/\{(\w+)\}/g)].map((m) => m[1]).sort(), cut);
  const found = new Set(), go = (w, left) => (left.length ? left.forEach((c, i) => c.startsWith(w.slice(-2)) && go(w + c[2], left.filter((_, j) => j !== i))) : found.add(w));
  cut.forEach((c, i) => go(c, cut.filter((_, j) => j !== i)));
  assert.deepEqual([...found], [word]);
}

// ---- guests ----
for (const [k, yes] of [["one", true], ["two", false], ["three", true]]) {
  const p = X.parties[k];
  assert.equal(X.inRow(p), yes);
  assert.equal(X.rows(p) > 0, yes);
  assert.equal(new Set(p.lines.map((l) => [...l].sort().join())).size, p.lines.length);
}
assert(X.parties.two.lines.every(([a, b]) => a < 4 && b > 3));
for (let run = 0; run < 60; run++) {
  const n = 2 + any(6), lines = range(n).flatMap((i) => range(i).map((j) => [j, i])).filter(() => chance() < 0.5), p = { n, lines }, r = X.rows(p);
  assert.equal(X.inRow(p), r > 0);
  assert.equal(X.rowsBySums(p), r);
  const q = X.byQuestions(p);
  assert(q.asked <= (n * (n - 1)) / 2 + 1);
  if (q.left) assert(q.left.length === n - 1 && X.inRow({ n, lines: q.left }));
}
// numbers in the text
const fact = (n) => range(n).reduce((p, i) => p * (i + 1), 1);
assert(Math.abs(fact(20) / 2.4e18 - 1) < 0.02 && Math.round(fact(20) / 1e9 / 31557600) === 77);
assert(21 * 22 === 462 && 462 * 23 === 10626 && 462 < 1000);
assert(20 * 2 ** 20 < 21e6 && (20 * 20 * 2 ** 20) / 1e9 < 0.5 && 60 * 2 ** 60 > 1e19);
{
  let c = 1;
  for (let i = 0; i < 20; i++) c = (c * (1e6 - i)) / (i + 1);
  assert(c > 1e101 && c < 1e102);
}

// ---- wishes ----
for (const k of ["two", "three"]) {
  const c = X.cards[k];
  assert(c.every((x) => x.length === (k === "two" ? 2 : 3)));
  assert.equal(invitations(6).filter((i) => X.good(c, i)).length, 1);
}
for (let run = 0; run < 3000; run++) {
  const n = 3 + any(4), c = X.drawn(n, any(14), chance, 1 + any(2)), can = invitations(n).filter((i) => X.good(c, i)), is = X.two(c, n);
  assert.equal(!!is, can.length > 0);
  if (is) assert(X.good(c, is));
  // the chain from "g comes" to "g stays away" and back
  if (!is) {
    const to = {};
    for (const x of c) for (const w of x) (to[-w] ??= []).push(...(x.length === 1 ? x : x.filter((v) => v !== w)));
    const from = (w) => { const s = new Set([w]); for (const v of s) (to[v] ?? []).forEach((u) => s.add(u)); return s; };
    assert(range(n).some((i) => from(i + 1).has(-i - 1) && from(-i - 1).has(i + 1)));
  }
}
for (let run = 0; run < 400; run++) {
  const n = 4 + any(2), c = X.drawn(n, 1 + any(6), chance, 4), q = X.cut(c, n);
  assert(q.list.every((x) => x.length <= 3));
  assert.equal(q.n - n, c.length);
  for (const i of invitations(n)) assert.equal(X.good(c, i), !!X.search([...q.list, ...range(n).map((g) => [i[g + 1] ? g + 1 : -g - 1])], q.n).is);
}
for (let k = 4; k < 11; k++) {
  const q = X.cut([range(k).map((i) => i + 1)], k);
  assert(q.list.length === k - 2 && q.n === 2 * k - 3);
}
for (let run = 0; run < 1500; run++) {
  const n = 6, m = any(40), c = X.drawn(n, m, chance), can = invitations(n).filter((i) => X.good(c, i)), s = X.search(c, n).is;
  assert.equal(!!s, can.length > 0);
  if (m <= 7) assert(s);
  const h = c.map((x) => x.map((w, i) => (i ? -Math.abs(w) : w))), who = X.shy(h), ok = invitations(n).filter((i) => X.good(h, i));
  assert.equal(!!who, ok.length > 0);
  if (who) assert(X.good(h, Object.fromEntries(range(n).map((i) => [i + 1, who.has(i + 1)]))) && ok.every((i) => [...who].every((g) => i[g])));
}
assert(Math.abs(2 * (7 / 8) ** 5.2 - 0.9988) < 5e-5);
says("0.9988^n");

// ---- the jigsaw ----
const kinds = X.kinds();
assert.equal(new Set(kinds.map((t) => [t.s, t.a, t.c, t.b, t.a2].join())).size, 32);
for (const d of ["0,0", "0,1", "1,0", "1,1"]) assert.equal(kinds.filter((t) => t.down.join() === d).length, 8);
for (let a = 0; a < 8; a++) for (let b = 0; b < 8; b++) assert.equal(X.below(X.lay(a, b)), a * b);
for (let run = 0; run < 100; run++) {
  const a = any(64), b = any(32);
  assert.equal(X.below(X.lay(a, b, 6, 5)), a * b);
}
assert.deepEqual([35, 21, 37].map((n) => range(64).filter((v) => (v & 7) * (v >> 3) === n).length > 0), [true, true, false]);
// tiles for a machine that says yes if the strip holds two equal letters, first letter given, second one free
{
  const rules = {
    start: { a: ["a", "sawA", 1], b: ["b", "sawB", 1], " ": [" ", "no", 0] },
    sawA: { a: ["a", "yes", 0], b: ["b", "no", 0], " ": [" ", "no", 0] },
    sawB: { a: ["a", "no", 0], b: ["b", "back", -1], " ": [" ", "no", 0] },
    back: { a: ["a", "no", 0], b: ["b", "yes", 0], " ": [" ", "no", 0] },
  };
  const signs = ["a", "b", " "], tiles = X.tilesFor(rules, signs), any1 = signs, blank = [" "];
  const good = (m) => !m.includes(",") || m.endsWith(",yes");
  assert.deepEqual(X.fillings(tiles, [["a,start"], any1, any1, blank], 4, good).map((f) => f.split(" ")[1]).filter((x, i, l) => l.indexOf(x) === i), ["a"]);
  assert.equal(X.fillings(tiles, [["b,start"], ["b"], blank, blank], 4, good).length, 1);
  assert.equal(X.fillings(tiles, [["b,start"], ["a"], blank, blank], 4, good).length, 0);
  // every upper rim is continued in exactly one way
  for (const x of signs) for (const y of signs) assert.equal(X.fillings(tiles, [[`${x},start`], [y], blank, blank], 4, () => true).length, 1);
}

// ---- streets ----
{
  const all = [[[1, 2]], [[1], [-1]], [[1, -2], [-1]], [[1, 2], [-1, -2]], [[-1, 2], [1], [-2]], [[1, 2], [-1], [-2]]];
  for (const c of all) {
    const can = invitations(2).filter((i) => X.good(c, i)).length > 0, w = X.walks(X.lanes(c, 2));
    assert.equal(w.length > 0, can, JSON.stringify(c));
    for (const way of w) {
      const right = [1, 2].map((g) => way.indexOf(`L${g}`) < way.indexOf(`R${g}`));
      assert(X.good(c, { 1: right[0], 2: right[1] }));
      way.forEach((v, i) => v[0] === "K" && assert.equal(way[i - 1].slice(1), way[i + 1].slice(1)));
    }
  }
  assert(X.walks(X.lanes(X.street, 3), 1).length);
  for (const i of invitations(3)) assert.equal(X.reached(X.street, [i[1], i[2], i[3]]).every(Boolean), X.good(X.street, i));
  // without one-way lanes: three guests for each point, on small nets
  for (let run = 0; run < 150; run++) {
    const n = 4, l = range(n).flatMap((a) => range(n).map((b) => [a, b])).filter(([a, b]) => a !== b && b !== 0 && a !== n - 1 && chance() < 0.5);
    const lines = [...range(n).flatMap((v) => [[3 * v, 3 * v + 1], [3 * v + 1, 3 * v + 2]]), ...l.map(([a, b]) => [3 * a + 2, 3 * b])];
    const go = (x, seen) => seen.length === n || l.some(([a, b]) => a === x && !seen.includes(b) && go(b, [...seen, b]));
    assert.equal(X.inRow({ n: 3 * n, lines }), range(n).some((x) => go(x, [x])));
  }
}

// ---- guards, amounts ----
assert.equal(X.post(X.museum.lines, 5).at, null);
assert.equal(X.post(X.museum.lines, 6).at.length, 6);
for (let run = 0; run < 300; run++) {
  const n = 7, lines = range(n).flatMap((i) => range(i).map((j) => [j, i])).filter(() => chance() < 0.4), k = any(6), r = X.post(lines, k);
  const can = range(2 ** n).some((v) => range(n).filter((i) => (v >> i) & 1).length <= k && lines.every(([a, b]) => (v >> a) & 1 || (v >> b) & 1));
  assert.equal(!!r.at, can);
  assert(r.cases <= 2 ** k);
}
for (let run = 0; run < 200; run++) {
  const a = range(8).map(() => 1 + any(30)), t = any(150);
  assert.equal(X.reach(a, t), range(256).some((v) => a.reduce((s, x, i) => s + ((v >> i) & 1 ? x : 0), 0) === t));
}
assert.equal(60 * 25000, 1500000);
{
  const e = X.numbers([[-1, 2], [1, -2]], 2);
  assert.deepEqual(e.out.slice(0, 4).map(Number), [1001, 1010, 110, 101]);
  assert.equal(e.target, 1133n);
  says("1001,\\ 1010,\\ 110,\\ 101");
  for (let run = 0; run < 60; run++) {
    const c = X.drawn(3, 1 + any(5), chance), { out, target } = X.numbers(c, 3);
    const sums = new Set([0n]);
    for (const x of out) for (const s of [...sums]) sums.add(s + x);
    assert.equal(sums.has(target), invitations(3).some((i) => X.good(c, i)));
  }
}
// round trips
for (let run = 0; run < 60; run++) {
  const n = 5, lines = range(n).flatMap((i) => range(i).map((j) => [j, i])).filter(() => chance() < 0.4), k = X.know({ n, lines }), N = n + 1, d = (a, b) => (a === n || b === n || k[a][b] ? 1 : 1000 * N + 1);
  let best = Infinity;
  const go = (way) => (way.length === N ? (best = Math.min(best, way.reduce((s, x, i) => s + d(x, way[(i + 1) % N]), 0))) : range(N).forEach((x) => way.includes(x) || go([...way, x])));
  go([n]);
  assert.equal(best === N, X.inRow({ n, lines }));
  assert(best === N || best > 1000 * N);
}
