// By numbers: what the pieces and the text say.
import assert from "node:assert/strict";
import * as X from "./math.js";
const eq = assert.deepEqual, near = (a, b, e = 1e-9) => assert(Math.abs(a - b) < e, `${a} ${b}`), sum = (l) => l.reduce((a, b) => a + b, 0);
const G = X.all(4), key = (p) => p.join("");
eq(X.sizes, [0, 1, 2, 3, 4].map((k) => G.filter((p) => X.kind(p) === k).length));

// the exchanges: the lines between the kinds, and the ways back, counted one by one
const T = G.filter((p) => X.kind(p) === 1);
for (const p of G) {
  const to = [0, 0, 0, 0, 0];
  T.forEach((t) => to[X.kind(X.after(t, p))]++);
  eq(to, X.steps[X.kind(p)]);
}
const count = (k, n) => {
  const step = G.filter((p) => X.kind(p) === k);
  let ways = new Map(G.map((p) => [key(p), +(X.kind(p) === 0)]));
  for (let i = 0; i < n; i++) {
    const next = new Map(G.map((p) => [key(p), 0]));
    for (const p of G) for (const t of step) next.set(key(X.after(t, p)), next.get(key(X.after(t, p))) + ways.get(key(p)));
    ways = next;
  }
  return ways;
};
eq([0, 1, 2, 3, 4, 5, 6, 7, 8].map((n) => count(1, n).get("0123")), [1, 0, 6, 0, 120, 0, 3936, 0, 140160]);
for (const k of [1, 2, 3, 4]) for (let n = 0; n <= 7; n++) eq(BigInt(count(k, n).get("0123")), X.waysBack(k, n));
eq([1, 2, 3].map((n) => Number(X.waysBack(3, n))), [0, 8, 32]);
let w = [1n, 0n, 0n, 0n, 0n];
for (let n = 1; n <= 6; n++) (w = X.oneMore(w)), eq(w[0], X.waysBack(1, n)), eq(w.reduce((a, b) => a + b), 6n ** BigInt(n));
for (let n = 2; n <= 12; n += 2) near((2 * 6 ** n + 18 * 2 ** n) / (24 * 6 ** n), 1 / 12 + 0.75 / 3 ** n);
for (let n = 1; n <= 12; n++) near(Number(X.waysBack(3, n)) / 8 ** n, 1 / 12 + (-0.5) ** n / 6);

// the table
X.rows.forEach((a, i) => X.rows.forEach((b, j) => eq(X.pair(a, b), i === j ? 24 : 0)));
eq(sum(X.rows.map((r) => r[0] ** 2)), 24);
eq([0, 1, 2, 3, 4].map((i) => X.number(i, 1)), [6, -6, 0, 2, -2]);
const parts = (l) => X.rows.map((r) => X.pair(r, l) / 24);
eq(parts([4, 2, 0, 1, 0]), [1, 0, 0, 1, 0]), eq(parts([6, 0, 2, 0, 2]), [1, 0, 1, 0, 1]), eq(parts([8, 0, 0, 2, 0]), [1, 1, 0, 1, 1]);
eq(parts([9, 3, 1, 0, -1]), [1, 0, 1, 2, 0]), eq(parts([9, 1, 1, 0, 1]), [1, 0, 1, 1, 1]), eq(parts([12, 2, 0, 0, 0]), [1, 0, 1, 2, 1]);
// "find the last row": which whole rows are perpendicular to the four others and have 24
{
  const known = [0, 1, 3, 4].map((i) => X.rows[i]), good = [], R = [-3, -2, -1, 0, 1, 2, 3];
  for (const a of R) for (const b of R) for (const c of R) for (const d of R) for (const e of R) { const r = [a, b, c, d, e]; if (known.every((k) => X.pair(k, r) === 0) && X.pair(r, r) === 24) good.push(r); }
  eq(good.length, 2), good.forEach((r) => eq(r.map(Math.abs), [2, 0, 2, 1, 0]));
}
// moves given by single numbers: only two ways
eq([1, -1].filter((s) => G.every((a) => G.every((b) => { const f = (p) => s ** X.circles(p).filter((c) => c.length % 2 === 0).length; return f(X.after(a, b)) === f(a) * f(b); }))), [1, -1]);

// the diagonal
for (const p of G) {
  near(X.trace(X.matrix(p)), X.inPlace(p)), near(X.trace(X.turned(p)), X.inPlace(p));
  const m = X.turned(p);
  for (let i = 1; i < 4; i++) near(m[0][i], 0), near(m[i][0], 0);
  assert(m.flat().every((x) => [0, 1, -1].includes(x + 0 || 0)));
}
// averages of powers of the number of cards in place
for (const [n, l] of [[2, [1, 2]], [3, [1, 2, 5]], [4, [1, 2, 5, 15]], [5, [1, 2, 5, 15, 52]]]) l.forEach((b, k) => near(sum(X.all(n).map((p) => X.inPlace(p) ** (k + 1))) / X.all(n).length, b));

// the cube: turns as matrices with one 1 or -1 in each row and column and determinant 1
const turns = [];
for (const p of X.all(3)) for (const s of [1, -1]) for (const t of [1, -1]) for (const u of [1, -1]) {
  const f = ([...v]) => { const o = [0, 0, 0]; v.forEach((x, i) => (o[p[i]] = x * [s, t, u][i])); return o; };
  const odd = X.circles(p).filter((c) => c.length === 2).length;
  if (s * t * u * (-1) ** odd === 1) turns.push(f);
}
eq(turns.length, 24);
const D = [[1, 1, 1], [1, 1, -1], [1, -1, 1], [-1, 1, 1]], line = (v) => D.findIndex((d) => [1, -1].some((s) => d.every((x, i) => x === s * v[i])));
const faces = [0, 1, 2].flatMap((i) => [1, -1].map((s) => [0, 1, 2].map((j) => (i === j ? s : 0)))), corners = [1, -1].flatMap((x) => [1, -1].flatMap((y) => [1, -1].map((z) => [x, y, z])));
const edges = [0, 1, 2].flatMap((i) => [1, -1].flatMap((s) => [1, -1].map((t) => { const e = [s, t]; e.splice(i, 0, 0); return e; })));
const lists = [[], [], [], []], names = new Set();
for (const f of turns) {
  const p = D.map((d) => line(f(d))), k = X.kind(p), fix = (l) => l.filter((v) => f(v).every((x, i) => x === v[i])).length;
  names.add(key(p));
  [faces, corners, edges].forEach((l, i) => (lists[i][k] = fix(l)));
  const tr = sum([0, 1, 2].map((i) => f([0, 1, 2].map((j) => +(i === j)))[i]));
  eq(tr, X.rows[4][k]);
}
eq(names.size, 24);
[0, 1, 2].forEach((i) => eq(lists[i], X.seen[i][1]));
// the die
eq(X.blur([1, 1, 1, 1, 1, 1]), [1, 1, 1, 1, 1, 1]), eq(X.blur([1, -1, 0, 0, 0, 0]), [0, 0, 0, 0, 0, 0]), eq(X.blur([1, 1, -1, -1, 0, 0]), [-0.5, -0.5, 0.5, 0.5, 0, 0]);
const other = (x) => x.map((_, i) => 3 * x[i ^ 1] - 4 * X.blur(x)[i]);
eq(other([1, 1, 1, 1, 1, 1])[0], -1), eq(other([1, -1, 0, 0, 0, 0])[0], -3), eq(other([1, 1, -1, -1, 0, 0])[0], 5);
{
  const f = { x: ([x]) => x, xy: ([x, y]) => x * y, xyz: ([x, y, z]) => x * y * z };
  for (const [n, c] of [["x", 1 / 3], ["xy", -1 / 3], ["xyz", -1]]) for (const v of corners) near(sum([0, 1, 2].map((i) => f[n](v.map((x, j) => (i === j ? -x : x))))) / 3, c * f[n](v));
}
// the ace
{
  const n = 52, r = 49 / 51, chance = (k) => 1 / n + (1 - 1 / n) * r ** k;
  let top = 1;
  for (let k = 1; k <= 120; k++) (top = top * (1 - 2 / n) + (1 - top) * (1 / ((n * (n - 1)) / 2))), near(top, chance(k), 1e-12);
  assert(chance(99) <= 2 / n && chance(98) > 2 / n);
}
// methane
const shapes = (h) => X.pitches(5, 1.3, h).map((p) => p.motions.length).sort();
eq(shapes(0), [1, 2, 3, 3]), eq(shapes(1), [1, 1, 1, 2, 2, 2]), eq(shapes(2), Array(9).fill(1));
for (let a = 2; a <= 10; a += 0.5) for (let b = 0.2; b <= 4; b += 0.2) for (const h of [0, 1, 2]) assert(X.pitches(a, b, h).length <= [4, 6, 9][h]), eq(sum(X.pitches(a, b, h).map((p) => p.motions.length)), 9);
{
  // the list of the fifteen dimensions, from the moves of the tetrahedron
  const H = X.atoms.slice(1), lin = (p) => { const M = [0, 1, 2].map(() => [0, 0, 0]); H.forEach((v, i) => v.forEach((x, c) => H[p[i]].forEach((y, r) => (M[r][c] += (x * y) / 4)))); return M; };
  const det = (m) => m[0][0] * (m[1][1] * m[2][2] - m[1][2] * m[2][1]) - m[0][1] * (m[1][0] * m[2][2] - m[1][2] * m[2][0]) + m[0][2] * (m[1][0] * m[2][1] - m[1][1] * m[2][0]);
  for (const p of G) {
    const m = lin(p), k = X.kind(p), t = X.trace(m);
    near(t, X.rows[3][k]), near(det(m) * t, X.rows[4][k]), near((1 + X.inPlace(p)) * t, [15, 3, -1, 0, -1][k]);
  }
}
eq([15, 3, -1, 0, -1].map((x, i) => x - X.rows[3][i] - X.rows[4][i]), [9, 3, 1, 0, -1]);
// the square and the quaternions
eq([X.squareAverage("square"), X.squareAverage("quaternions")], [1, -1]);
// the icosahedron
{
  const size = [1, 15, 20, 12, 12], f = (1 + Math.sqrt(5)) / 2, S = [3, -1, 0, f, 1 - f], C = [12, 0, 0, 2, 2], p = (a, b) => sum(size.map((n, i) => n * a[i] * b[i])) / 60;
  near(p(S, S), 1), near(p(C, C), 4), near(p(C, [1, 1, 1, 1, 1]), 1), near(p(C, S), 1), near(1 + 2 * Math.cos((2 * Math.PI) / 5), f), near(1 + 2 * Math.cos((4 * Math.PI) / 5), 1 - f);
  const four = [];
  for (let a = 1; a < 8; a++) for (let b = a; b < 8; b++) for (let c = b; c < 8; c++) if (a * a + b * b + c * c === 50) four.push([a, b, c]);
  eq(four, [[3, 4, 5]]);
}
// the determinant for three cards
{
  const S3 = X.all(3), even = S3.filter((p) => X.circles(p).length !== 2), odd = S3.filter((p) => X.circles(p).length === 2), x = new Map([...even, ...odd].map((p, i) => [key(p), [2, 3, 5, 7, 11, 14][i]]));
  const M = S3.map((g) => S3.map((h) => x.get(key(X.after(g, X.undo(h)))))), det = (m) => (m.length === 1 ? m[0][0] : sum(m[0].map((v, j) => (j % 2 ? -1 : 1) * v * det(m.slice(1).map((r) => r.filter((_, i) => i !== j))))));
  const [a, b, c, p, q, r] = [2, 3, 5, 7, 11, 14], three = a * a + b * b + c * c - a * b - b * c - c * a - (p * p + q * q + r * r - p * q - q * r - r * p);
  eq(det(M), (a + b + c + p + q + r) * (a + b + c - p - q - r) * three ** 2);
}
// what the die says
assert(X.dieSays([1, 0, 0, 0, 0, 0], 0).startsWith("At the beginning. Not all")), assert(X.dieSays([1, 1, 1, 1, 1, 1], 1).endsWith("equal."));
