// By numbers: what the pieces and the text say.
import assert from "node:assert/strict";
import * as X from "./math.js";
const { range } = X, bits = (m, n) => range(n).map((i) => !!(m >> i & 1));
const graphs = function* (n) { for (let m = 0; m < 2 ** (n * n); m++) yield range(n).map((i) => range(n).filter((j) => m >> (i * n + j) & 1)); };

// ---- rings ----
for (let n = 1; n <= 7; n++) for (let s = 0; s < 2 ** n; s++) {
  const says = bits(s, n), good = range(2 ** n).map((c) => bits(c, n)).filter((c) => range(n).every((i) => X.agrees(says, c, i)));
  assert.equal(good.length, says.filter((x) => !x).length % 2 ? 0 : 2);
  if (good.length) good[0].forEach((c, i) => assert.notEqual(c, good[1][i]));
}
assert.equal(X.fits([[1], [2], [3], [4], [5], [6], []]).length, 1);

// ---- words, the guard dog, questions ----
const q = (k) => range(k).flatMap((i) => [[2 * i + 1], [2 * i]]); // letters as pairs
const table = (list, k, f, out) => { const all = X.fits(list); assert.equal(all.length, 2 ** k); all.forEach((c) => assert.equal(c[out], f(...range(k).map((i) => c[2 * i])))); };
table([...q(1), [0]], 1, (a) => !a, 2);
table([...q(1), [0], [2]], 1, (a) => a, 3);
table([...q(2), [0], [2], [4, 5]], 2, (a, b) => a && b, 6);
table([...q(2), [0, 2], [4]], 2, (a, b) => a || b, 5);
for (const list of graphs(3)) { const L = [...list, [3, 0]]; assert.deepEqual(X.fits(L).map((c) => c.slice(0, 3)), X.fits(list).filter((c) => c[0])); }

// ---- no ring, no odd ring, the careful rules ---- all collections with at most four notes
for (let n = 1; n <= 4; n++) for (const list of graphs(n)) {
  const f = X.fits(list), g = X.ground(list);
  if (!X.oddRing(list)) assert(f.length > 0);
  if (g.every((c) => c !== null)) assert.equal(f.length, 1);
  f.forEach((c) => g.forEach((x, i) => assert(x === null || x === c[i])));
}
for (let m = 0; m < 2 ** 10; m++) { // five notes that point only to earlier ones
  let k = 0;
  const list = range(5).map((i) => range(i).filter(() => m >> k++ & 1));
  assert.equal(X.fits(list).length, 1);
}
assert.deepEqual(X.ground([[1], [0], [0, 1]]), [null, null, null]);
assert(X.fits([[1], [0], [0, 1]]).every((c) => !c[2]));
assert.deepEqual(X.riddles.map((l) => X.fits(l).length > 0), [true, false, true, false, true]);
assert.deepEqual(Object.values(X.nets).map((l) => [X.ground(l).filter((c) => c === null).length, X.fits(l).length]), [[0, 1], [3, 2], [4, 0]]);
{ // each denies the next two: three fits of the endless row are the three rhythms
  const n = 14, f = X.fits(range(n).map((i) => (i < n - 2 ? [i + 1, i + 2] : [i])).map((l, i) => (i < n - 2 ? l : [(i + 1) % 2 + n - 2])));
  assert(f.every((c) => range(n - 5).every((i) => c[i] === c[i + 3] && [c[i], c[i + 1], c[i + 2]].filter(Boolean).length === 1)));
}

// ---- games ----
const trues = (take, n = 60) => X.ground(X.piles(n, take)).map((c, i) => (c ? i : -1)).filter((i) => i >= 0);
assert(trues([1, 2, 3]).every((i) => i % 4 === 0));
assert.deepEqual(trues([1, 3, 4], 200), range(201).filter((i) => [0, 2].includes(i % 7)));
// what the silence means: play against the calls, all games with three positions, and some with five
const plays = (list) => { // for each position: can whoever moves force a win within n moves
  let win = list.map(() => false), lose = list.map(() => false);
  for (let r = 0; r < 2 * list.length + 2; r++) { const w = list.map((l) => l.some((j) => lose[j])), v = list.map((l) => l.every((j) => win[j])); (win = w), (lose = v); }
  return list.map((_, i) => (win[i] ? false : lose[i] ? true : null));
};
for (const list of graphs(3)) assert.deepEqual(plays(list), X.ground(list));

// ---- problems ----
for (const n of [99, 100]) {
  const exact = range(n + 1).filter((f) => n - f === range(n).filter((k) => k + 1 === f).length), least = range(n + 1).filter((f) => n - f === range(n).filter((k) => f >= k + 1).length);
  assert.deepEqual([exact, least], [[n - 1], n % 2 ? [] : [n / 2]]);
}
const a = range(13).map((n) => X.fits(range(n).map((i) => [i - 1, i + 1].filter((j) => j >= 0 && j < n))).length);
assert.deepEqual(a.slice(1, 9), [1, 2, 2, 3, 4, 5, 7, 9]);
for (let n = 4; n < 13; n++) assert.equal(a[n], a[n - 2] + a[n - 3]);
for (let n = 1; n < 9; n++) assert.deepEqual(X.fits(range(n).map((i) => range(n).slice(i + 1))), [range(n).map((i) => i === n - 1)]);
const s = "gives a sentence with more than twenty words when it stands after its own quotation";
assert.equal(`${s} ${s}`.split(" ").length, 30);
assert("has more than ten letters, all told".replace(/[^a-z]/gi, "").length > 10);
