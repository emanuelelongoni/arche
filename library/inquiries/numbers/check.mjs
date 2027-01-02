// By numbers: what the pieces and the text say.
import assert from "node:assert/strict";
import * as X from "./math.js";
const { range } = X, other = { L: "R", R: "L" };
const words = (n) => (n ? words(n - 1).flatMap((w) => [w + "L", w + "R"]) : [""]);
const upto = (n) => range(n + 1).flatMap(words);

// ---- who wins, by playing everything, against the sum of the values ----
const memo = new Map();
const wins = (rows, who) => {
  const key = [...rows].filter(Boolean).sort().join() + who;
  if (!memo.has(key)) memo.set(key, X.moves(rows, who).some((m) => !wins(X.pull(rows, m), other[who])));
  return memo.get(key);
};
const sign = (rows) => (wins(rows, "L") ? (wins(rows, "R") ? "both" : 1) : wins(rows, "R") ? -1 : 0);
const small = upto(3);
for (const a of small) for (const b of small) for (const c of small) assert.equal(sign([a, b, c]), Math.sign(X.total([a, b, c])));
for (const a of upto(5)) for (const b of upto(4)) assert.equal(sign([a, b]), Math.sign(X.total([a, b])));
for (const r of Object.values(X.starts)) assert.equal(sign(r), Math.sign(X.total(r)));
assert.equal(new Set(Object.values(X.starts).map((r) => Math.sign(X.total(r)))).size, 3);
for (const r of [["L", "R"], ["LR", "LR", "R"], ["LRR", "LRR", "RL"]]) assert.equal(sign(r), 0);
assert.deepEqual([sign(["LL", "R"]), sign(["LR", "R"]), sign(["LR"])], [1, -1, 1]);

// ---- rows and numbers ----
const all = upto(8);
assert.equal(new Set(all.map(X.value)).size, all.length);
for (const w of all) {
  assert.equal(X.row(X.value(w)), w);
  for (const [who, s] of [["L", 1], ["R", -1]]) for (const m of X.moves([w], who)) assert(s * X.total(X.pull([w], m)) < s * X.value(w));
  const c = X.counts(w), v = X.value(w), fine = Math.abs(c[c.length - 1] ?? 1);
  if (v > 0) assert(X.moves([w], "L").some((m) => v - X.total(X.pull([w], m)) === fine));
}
assert.deepEqual(["LR", "LRR", "LLRL", "LRL", "LRRR"].map(X.value), [0.5, 0.25, 1.75, 0.75, 0.125]);
assert.deepEqual(words(3).map(X.value).filter((v) => v > 0).sort((a, b) => b - a), [3, 1.5, 0.75, 0.25]);
for (let n = 0; n < 6; n++) assert.equal(upto(n).length, 2 ** (n + 1) - 1);
for (const r of X.riddles) assert(X.row(-X.total(r)).length >= 1 && X.row(-X.total(r)).length <= 5, String(X.total(r)));

// ---- the simplest number ----
const eighths = range(129).map((i) => (i - 64) / 8);
for (const a of eighths) for (const b of eighths) {
  if (a >= b) continue;
  const x = X.simplest(a, b), inside = all.filter((w) => a < X.value(w) && X.value(w) < b), min = Math.min(...inside.map((w) => w.length));
  if (inside.length) assert.deepEqual(inside.filter((w) => w.length === min).map(X.value), [x]);
}
assert.deepEqual([X.simplest(0, 1), X.simplest(0, 0.25), X.simplest(2, 7)], [0.5, 0.125, 3]);
// whoever begins loses G - x, where G is a position with the moves a and b
for (const a of small) for (const b of small) {
  if (X.value(a) >= X.value(b)) continue;
  const minus = X.mirror(X.row(X.simplest(X.value(a), X.value(b))));
  assert(wins([b, minus], "L"));
  for (const m of X.moves([minus], "L")) assert(!wins([b, ...X.pull([minus], m)], "L")); // Rob answers in G
  for (const m of X.moves([minus], "R")) assert(!wins([a, ...X.pull([minus], m)], "R"));
}

// ---- endless rows ----
assert.equal(X.row(1 / 3, 9), "LRRLRLRLR");
assert.equal(X.row(Math.SQRT2, 9), "LLRRLLRLR");
assert(Math.abs(X.value("LR".repeat(20)) - 2 / 3) < 1e-9);
assert.deepEqual([[9, 8], [25, 32], [121, 128], [529, 512], [2025, 2048], [8281, 8192]], [[3, 2], [5, 4], [11, 8], [23, 16], [45, 32], [91, 64]].map(([a, b]) => [a * a, 2 * b * b]));
assert(181 ** 2 < 2 * 128 ** 2 && 2 ** 17 > 100000 && 100 / 131072 < 1 / 1000);
for (const [p, q] of [[1, 3], [3, 5], [5, 7], [22, 7]]) { // a rhythm
  let c = p, n = 0, left = [], at = [0, 1];
  const w = X.row(p / q, 40);
  assert(range(8).some((i) => range(13).slice(1).some((k) => w.slice(8 + i, 20 + i) === w.slice(8 + i + k, 20 + i + k))), `${p}/${q}`);
}

// ---- the product from the conditions ----
const opts = (x) => { const w = X.row(x); return { L: X.moves([w], "L").map((m) => X.total(X.pull([w], m))), R: X.moves([w], "R").map((m) => X.total(X.pull([w], m))) }; };
const values = upto(4).map(X.value);
for (const x of values) for (const y of values) {
  const a = opts(x), b = opts(y), t = (p, q) => p * y + x * q - p * q;
  const low = [...a.L.flatMap((p) => b.L.map((q) => t(p, q))), ...a.R.flatMap((p) => b.R.map((q) => t(p, q)))];
  const high = [...a.L.flatMap((p) => b.R.map((q) => t(p, q))), ...a.R.flatMap((p) => b.L.map((q) => t(p, q)))];
  assert.equal(X.simplest(Math.max(-Infinity, ...low), Math.min(Infinity, ...high)) + 0, x * y + 0);
}

// ---- dominoes and the cake ----
const board = (n) => [X.wins("0".repeat(n * n), n, "L"), X.wins("0".repeat(n * n), n, "R")];
assert.deepEqual([1, 2, 3, 4].map(board), [[false, false], [true, true], [true, true], [true, true]]);
assert(!X.wins("1010", 2, "R") && X.wins("1010", 2, "L") && !X.wins("1100", 2, "L"));
const c = [NaN, -1];
for (let n = 2; n < 40; n++) {
  c[n] = X.simplest(Math.max(...range(n - 1).map((i) => c[i + 1] + c[n - 1 - i])), 2 * (n - 1));
  assert.equal(c[n], Math.floor(n / 2) - 1);
}
