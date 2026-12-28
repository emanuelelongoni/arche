// By numbers: what the pieces and the text say.
import assert from "node:assert/strict";
import * as X from "./math.js";
const near = (a, b, e = 1e-9) => assert(Math.abs(a - b) < e, `${a} is not ${b}`);
const all = (n) => Array.from({ length: 2 ** n }, (_, m) => Array.from({ length: n }, (_, i) => ((m >> i) & 1 ? 1 : -1)));
const a = [1];
for (let k = 1; k <= 500000; k++) a.push((a[k - 1] * (2 * k - 1)) / (2 * k));

// cut and move is a bijection between the walks that end at home and those that never go below their start
for (const n of [2, 4, 6, 8, 10, 12, 14]) {
  const walks = all(n), level = walks.filter(X.isLevel), over = walks.filter(X.neverBelow), away = walks.filter(X.neverBack);
  const made = new Set(level.map((s) => X.move(s).join()));
  assert.deepEqual([...made].sort(), over.map(String).sort());
  for (const s of level) assert.deepEqual(X.back(X.move(s)), s);
  assert.equal(away.length, level.length);
  assert.equal(new Set(over.map((s) => X.lift(s).join())).size * 2, over.length);
  assert(over.every((s) => X.heights(X.lift(s)).slice(1).every((h) => h > 0)));
  near(level.length / 2 ** n, X.level(n / 2));
  // the last tie
  for (let k = 0; k <= n / 2; k++) near(walks.filter((s) => X.heights(s).lastIndexOf(0) === 2 * k).length / 2 ** n, a[k] * a[n / 2 - k]);
}
near(a[10], 184756 / 1048576);
for (let n = 1; n < 2000; n++) assert(a[n] ** 2 >= 1 / (4 * n) - 1e-15 && a[n] ** 2 <= 1 / (2 * n + 1));
near(1 / a[500000], 1250, 5);
for (const [n, mean] of [[50, 15.9], [500, 50.5], [5000, 159.6]]) near(2 * a.slice(0, n).reduce((s, x) => s + x), mean, 0.06);
const tie = (k) => a[k] * a[182 - k], upTo = (m) => Array.from({ length: m + 1 }, (_, k) => tie(k)).reduce((s, x) => s + x);
near(upTo(91), 0.502, 0.0005);
assert(upTo(4) > 0.1 && upTo(4) < 0.106);

// one house to the left: the smaller solution, for bent coins and for the tree
for (const p of [0.51, 0.6, 0.75, 0.9]) near(X.everLeft(p), (1 - p) / p, 1e-6);
near(X.everLeft(0.75), 1 / 3);

// once on average: exact, by linear equations, on rings and on a net with four streets at each place; and the knight
const solve = (m, b) => {
  const n = b.length;
  m = m.map((r, i) => [...r, b[i]]);
  for (let c = 0; c < n; c++) {
    const p = m.findIndex((r, i) => i >= c && Math.abs(r[c]) > 1e-9);
    [m[c], m[p]] = [m[p], m[c]];
    for (let i = 0; i < n; i++) if (i !== c && m[i][c]) { const f = m[i][c] / m[c][c]; for (let j = c; j <= n; j++) m[i][j] -= f * m[c][j]; }
  }
  return m.map((r, i) => r[n] / r[i]);
};
/** Mean visits to each place in a round from the place 0: v(z) = sum over the neighbours y of v(y) / streets at y, with v(0) = 1. */
const visits = (net) => solve(net.map((_, z) => net.map((near, y) => (z === y ? 1 : 0) - (z && near.includes(z) ? 1 / near.length : 0))), net.map((_, z) => (z ? 0 : 1)));
for (const n of [8, 12, 20]) for (const v of visits(Array.from({ length: n }, (_, i) => [(i + 1) % n, (i + n - 1) % n]))) near(v, 1);
for (const v of visits(Array.from({ length: 25 }, (_, i) => { const x = i % 5, y = Math.floor(i / 5); return [[1, 0], [4, 0], [0, 1], [0, 4]].map(([u, w]) => ((x + u) % 5) + 5 * ((y + w) % 5)); }))) near(v, 1);
const jumps = [[1, 2], [2, 1], [-1, 2], [-2, 1], [1, -2], [2, -1], [-1, -2], [-2, -1]];
const board = Array.from({ length: 64 }, (_, i) => jumps.map(([u, w]) => [(i % 8) + u, Math.floor(i / 8) + w]).filter((q) => q.every((c) => c >= 0 && c < 8)).map(([x, y]) => x + 8 * y));
const count = {};
for (const s of board) count[s.length] = (count[s.length] ?? 0) + 1;
assert.deepEqual(count, { 2: 4, 3: 8, 4: 20, 6: 16, 8: 16 });
near(visits(board).reduce((s, v) => s + v), 168, 1e-6);
const cube = (2n ** 27n * 3n ** 14n * 5n ** 3n * 7n ** 2n * 11n);
assert.equal(cube, 43252003274489856000n);
near(Number(cube) / 31557600 / 13.8e9, 100, 2);

// two coins and three
near(a.reduce((s, x) => s + x * x), 5.2, 0.05);
const three = a.slice(1).reduce((s, x) => s + x ** 3, 0);
assert(three > 0.39 && three < 5 / 8);
// the turned map: the chance to be at home after 2n steps, by counting all ways
let at = { "0,0": 1 };
for (let t = 1; t <= 12; t++) {
  const next = {};
  for (const k in at) for (const [u, w] of [[1, 0], [-1, 0], [0, 1], [0, -1]]) { const [x, y] = k.split(",").map(Number), q = `${x + u},${y + w}`; next[q] = (next[q] ?? 0) + at[k] / 4; }
  at = next;
  if (t % 2 === 0) near(at["0,0"], a[t / 2] ** 2);
}

// the string: each word ends at one place, and it is loose again with the chance 1/3
let words = { "": 1 }, home = 1;
const size = [1];
for (let t = 1; t <= 9; t++) {
  const next = {};
  for (const w in words) for (const c of "aAbB") { const v = X.add(w, c); next[v] = (next[v] ?? 0) + words[w] / 4; }
  words = next;
  size[t] = size[t - 1] + 4 * 3 ** (t - 1);
  assert.equal(size[t], 2 * 3 ** t - 1);
  assert.equal(Object.keys(words).filter((w) => w.length === t).length, 4 * 3 ** (t - 1));
}
let d = [1];
for (let t = 1; t <= 600; t++) { // only the length of the word matters
  const n = Array(t + 1).fill(0);
  d.forEach((c, l) => (l ? ((n[l + 1] += 0.75 * c), (n[l - 1] += 0.25 * c)) : (n[1] += c)));
  d = n;
  home += d[0];
}
near(home, 1.5, 1e-9);
assert.deepEqual(X.turns([..."abAB"].reduce(X.add, "")), [0, 0]);
assert.equal([..."abAB"].reduce(X.add, ""), "abAB");

// the rectangle: the heights are means, the squares fit, and the area is the least
const on = X.moron.map(() => true);
X.settle(X.right, on).forEach((v, i) => near(v, X.right[i]));
assert.deepEqual(X.moron.map(([i, j]) => X.right[i] - X.right[j]).sort((x, y) => x - y), [1, 4, 7, 8, 9, 10, 14, 15, 18]);
assert.equal(X.area(X.right), 33 * 32);
X.settle([32, 1, 30, 3, 20, 0], on, 200).forEach((v, i) => near(v, X.right[i]));
for (let i = 0; i < 2000; i++) assert(X.area([32, ...Array.from({ length: 4 }, () => 32 * Math.random()), 0]) >= 1056);

// the mayor
const two = X.streets(2), e2 = (f) => X.chances(2, two.filter((s) => f(...s)));
const blind = (x, y, u) => !(u === 2 || (x === 1 && u === 1)); // the three outer streets at (1, 0)
const examples = [e2(() => true), e2(blind), e2((x, y, u, v) => blind(x, y, u) && !(x === 0 && u === 1 && y === 0))];
[[0.75, 3], [9 / 16, 9 / 4], [0.75, 9 / 4]].forEach(([e, p], i) => (near(examples[i].e, e), near(examples[i].product, p)));
for (const R of [2, 4, 5]) {
  const town = X.streets(R), c = X.chances(R, town), f = (x, y) => c.h(x, y);
  near(X.energy(town, f), c.product, 1e-8);
  near(X.energy(town, X.even(R)), 4);
  const S = Array.from({ length: R }, (_, k) => 1 / (8 * k + 4)).reduce((s, x) => s + x);
  near(X.energy(town, X.slow(R)), 1 / S);
  for (let n = 1; n <= R; n++) assert.equal(town.filter(([x, y, u, v]) => Math.max(X.dist(x, y), X.dist(u, v)) === n).length, 8 * n - 4);
  for (let i = 0; i < 150; i++) {
    const open = town.filter(() => Math.random() < 0.75), q = X.chances(R, open);
    assert(q.product <= c.product + 1e-8);
    if (q.product) near(X.energy(open.filter(([x, y]) => q.h(x, y) !== undefined), q.h), q.product, 1e-7);
  }
}
let s = 0, far = 0;
while (s < 1) s += 1 / (8 * ++far - 4);
assert.equal(far, 419);

// the fan: no street twice, one way to each corner where rays begin, and the sums
for (const [dim, J] of [[2, 6], [3, 5]]) {
  const seen = new Set();
  let sum = 0;
  for (const r of X.fan(dim, J)) {
    const i = r.from.findIndex((c, k) => c !== r.to[k]);
    assert.equal(r.to[i] - r.from[i], 2 ** r.stage);
    for (let k = 0; k < 2 ** r.stage; k++) {
      const key = `${r.from.map((c, j) => (j === i ? c + k : c))}:${i}`;
      assert(!seen.has(key));
      seen.add(key);
      sum += 1 / dim ** (2 * r.stage + 2);
    }
  }
  near(sum, X.crowding(dim, J));
}
near(X.crowding(3, 200), 1);
near(X.crowding(2, 9), 5);
