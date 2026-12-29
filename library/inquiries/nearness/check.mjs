// By numbers: what the pieces and the text say.
import assert from "node:assert/strict";
import * as X from "./math.js";
const near = (a, b, e = 1e-9) => assert(Math.abs(a - b) <= e, `${a} is not near ${b}`);
const table = (list, n = 4) => {
  const d = Array.from({ length: n }, () => Array(n).fill(0));
  for (const [i, j, v] of list) d[i][j] = d[j][i] = v;
  return d;
};
const plain = table(X.tables.plain), valleys = table(X.tables.valleys), block = table([[0, 1, 1], [1, 2, 1], [2, 3, 1], [0, 3, 1], [0, 2, 2], [1, 3, 2]]);

// which tables are distances, trees, flat
for (const d of [plain, valleys, block, X.town, X.copies, X.three]) assert(X.isDistance(d));
assert(X.flat(plain) && !X.flat(valleys) && !X.flat(block));
assert(X.isTree(valleys) && X.isTree(X.copies) && !X.isTree(block) && !X.isTree(plain));
assert(X.flat(X.copies.map((r) => r.map(Math.sqrt))) && X.flat(valleys.map((r) => r.map(Math.sqrt))));

// new distances from old ones
for (const f of [(v) => Math.min(v, 1), Math.sqrt, (v) => v / 2]) for (const d of [plain, X.town, X.copies]) assert(X.isDistance(d.map((r) => r.map(f))));
assert(!X.isDistance([[0, 1, 4], [1, 0, 1], [4, 1, 0]]));

// rows: the largest difference is the distance, also without one column
for (const d of [X.town, X.copies, plain, valleys]) for (let x = 0; x < d.length; x++) for (let y = 0; y < x; y++) {
  const g = X.gaps(d, x, y);
  assert.equal(Math.max(...g), d[x][y]);
  for (let out = 0; out < d.length; out++) assert.equal(Math.max(...g.filter((_, i) => i !== out)), d[x][y]);
}
// the king: four villages, not five
{
  const king = (p, q) => Math.max(Math.abs(p[0] - q[0]), Math.abs(p[1] - q[1])), V = [[3, 3], [3, -3], [-3, 3], [-3, -3]];
  V.forEach((p, i) => (assert.equal(king(p, [0, 0]), 3), V.slice(0, i).forEach((q) => assert.equal(king(p, q), 6))));
  const all = [];
  for (let x = -3; x <= 3; x++) for (let y = -3; y <= 3; y++) if (king([x, y], [0, 0]) === 3) all.push([x, y]);
  const most = (have, from) => Math.max(have.length, ...from.map((p, i) => most([...have, p], from.slice(i + 1).filter((q) => king(p, q) === 6))));
  assert.equal(most([], all), 4);
}

// the copies: the common length, the three sums, the tree from each root
assert.equal(X.together(X.copies, 0, 1, 2), 2);
assert.deepEqual(X.sums(X.copies, 0, 1, 2, 3), [11, 15, 15]);
assert.deepEqual(X.sums(block, 0, 1, 2, 3).sort(), [2, 2, 4]);
for (let o = 0; o < 5; o++) {
  const rest = [0, 1, 2, 3, 4].filter((x) => x !== o);
  for (const x of rest) for (const y of rest) for (const z of rest) assert(X.together(X.copies, o, x, z) >= Math.min(X.together(X.copies, o, x, y), X.together(X.copies, o, y, z)));
  assert.deepEqual(X.drawing(X.copies, o).slice().sort(), rest);
}
// the three numbers and the three sums, on any table
{
  const rnd = X.random(5);
  for (let i = 0; i < 500; i++) {
    const p = Array.from({ length: 4 }, () => [rnd(), rnd()]), d = p.map((a) => p.map((b) => Math.sqrt(X.square(a, b))));
    const s = d[0][1] + d[0][2] + d[0][3];
    near(d[0][3] + d[1][2], s - 2 * X.together(d, 0, 1, 2));
    const r = X.diagonals(p);
    near(r.sides.reduce((a, b) => a + b) - r.across[0] - r.across[1], r.rest, 1e-12);
    assert(X.flat(d));
  }
}
// the cube: opposite corners and edges, for random points; and the best picture
for (const n of [2, 3, 5]) {
  const rnd = X.random(n), N = 2 ** n, P = Array.from({ length: N }, () => [rnd(), rnd(), rnd()]), q = (a, b) => a.reduce((s, v, i) => s + (v - b[i]) ** 2, 0);
  let across = 0, edges = 0, count = 0;
  for (let x = 0; x < N; x++) {
    if (x < (N - 1 - x)) across += q(P[x], P[N - 1 - x]);
    for (let i = 0; i < n; i++) if (!((x >> i) & 1)) (edges += q(P[x], P[x + 2 ** i])), count++;
  }
  assert.equal(count, n * 2 ** (n - 1));
  assert(across <= edges + 1e-12);
  for (let k = 1; k <= n; k++) assert(Math.sqrt(n * k) >= k - 1e-12 && Math.sqrt(k) <= k);
}
assert(Math.sqrt(101) > 10);

// many dimensions
{
  const all = X.crowd(10000, 40, X.random(5000 + 10000));
  assert.equal(all.length, 780);
  assert(all.every((c) => c > 4700 && c < 5300));
  assert(1e20 * Math.exp(-50) < 0.02 && Math.sqrt(5500 / 4500) < 1.11);
}

// somebody new: the two inequalities, and the same as a distance on four places
for (let a = 0; a <= 9; a++) for (let b = 0; b <= 9; b++) for (let c = 0; c <= 9; c++) {
  const f = [a, b, c], ok = !X.newcomer(X.three, f);
  if (a && b && c) assert.equal(ok, X.isDistance([...X.three.map((r, i) => [...r, f[i]]), [...f, 0]]));
  if (!a) assert.equal(ok, b === 5 && c === 6);
}
{
  const d = X.town, f = { 0: 4, 2: 3 };
  const g = X.carry(d, f);
  assert(g[0] === 4 && g[2] === 3 && !X.newcomer(d, g));
}

// the house of 1 and 2
for (let w = 0; w < 64; w++) {
  const wish = [0, 1, 2, 3, 4, 5].map((i) => 1 + ((w >> i) & 1)), n = X.resident(wish);
  wish.forEach((v, m) => assert.equal(X.house(m, n), v));
  assert(n > 5);
}

// four points and odd distances: the determinant leaves 4, and none is found
{
  const det = ([[a, b, c], [d, e, f], [g, h, i]]) => a * (e * i - f * h) - b * (d * i - f * g) + c * (d * h - e * g);
  for (let i = 0; i < 4000; i++) {
    const r = X.random(i), o = () => 1 + 2 * Math.floor(r() * 9), [a, b, c, p, q, s] = Array.from({ length: 6 }, o);
    const m = [[2 * a * a, a * a + b * b - p * p, a * a + c * c - q * q], [a * a + b * b - p * p, 2 * b * b, b * b + c * c - s * s], [a * a + c * c - q * q, b * b + c * c - s * s, 2 * c * c]];
    assert.equal(((det(m) % 8) + 8) % 8, 4);
  }
}
