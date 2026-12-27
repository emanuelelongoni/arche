// By numbers: what the pieces and the text say.
import assert from "node:assert/strict";
import * as X from "./math.js";
const { range, orders, run, sorted } = X;
const close = (a, b, e = 1e-9) => assert(Math.abs(a - b) < e, `${a} is not ${b}`);
let seed = 17;
const rnd = () => (seed = (seed * 48271) % 2147483647) / 2147483647, int = (n) => Math.floor(rnd() * n);
const pairs = (n) => range(n).flatMap((j) => range(j).map((i) => [i, j]));

// networks
{
  assert.equal(X.wrong(4, [[0, 1], [2, 3], [0, 2], [1, 3], [1, 2]]).length, 0);
  let few = 99;
  for (let len = 0; len <= 4; len++) for (let s = 0; s < 6 ** len; s++) if (!X.wrong(4, range(len).map((k) => pairs(4)[Math.floor(s / 6 ** k) % 6])).length) few = len;
  assert.equal(few, 99);
  for (let t = 0; t < 400; t++) {
    const n = 4 + int(2), g = range(int(12)).map(() => pairs(n)[int(pairs(n).length)]);
    assert.equal(X.wrong(n, g).length === 0, orders(n).every((p) => sorted(run(g, p).at(-1))));
    const x = range(n).map(() => int(9)), f = (v) => Math.floor(v / 3) ** 2;
    assert.deepEqual(run(g, x.map(f)).at(-1), run(g, x).at(-1).map(f));
  }
}
// boxes
{
  const lists = range(5).flatMap((n) => range(3 ** n).map((s) => range(n).map((i) => "abc"[Math.floor(s / 3 ** i) % 3])));
  const all = range(27).map((s) => Object.fromEntries([..."abc"].map((l, i) => [l, "abc"[Math.floor(s / 3 ** i) % 3]])));
  const fits = (box, fs) => lists.every((l) => fs.every((f) => String(box(l.map((x) => f[x]))) === String(box(l).map((x) => f[x]))));
  const one = all.filter((f) => new Set(Object.values(f)).size === 3);
  assert.deepEqual(Object.values(X.boxes).map((b) => fits(b.f, all)), [true, false, false, true]);
  assert.deepEqual(Object.values(X.boxes).map((b) => fits(b.f, one)), [true, true, false, true]);
  assert.equal(String(X.boxes.one.f(range(10).map((i) => i + 1))), "10,9,8,7,6,5,4,3,2");
  assert.equal(String(X.boxes.four.f(range(10).map((i) => i + 1))), "6,7,8,9,10,1,2,3,4,5");
}
// middles
{
  const T = [[0, 0], [7, 1], [2, 5]], same = (a, b) => Math.hypot(a[0] - b[0], a[1] - b[1]) < 1e-9;
  const fits = (k, A) => same(X.slant(A, X.middles[k].f(T)), X.middles[k].f(T.map((p) => X.slant(A, p))));
  assert.deepEqual(Object.keys(X.middles).map((k) => fits(k, [1, 0.7, 0.2, 1.5])), [true, false, false, false]);
  const c = Math.cos(1), s = Math.sin(1);
  for (const k in X.middles) assert(fits(k, [2 * c, -2 * s, 2 * s, 2 * c]) && fits(k, [1, 0, 0, -1]), k);
  const d = (p, q) => Math.hypot(p[0] - q[0], p[1] - q[1]), o = X.middles.around.f(T), h = X.middles.heights.f(T);
  close(d(o, T[0]), d(o, T[1])), close(d(o, T[1]), d(o, T[2]));
  close((h[0] - T[0][0]) * (T[2][0] - T[1][0]) + (h[1] - T[0][1]) * (T[2][1] - T[1][1]), 0);
  // the small triangle is a seventh
  const cut = (p, q, r, s2) => { const a = [q[0] - p[0], q[1] - p[1]], b = [s2[0] - r[0], s2[1] - r[1]], t = ((r[0] - p[0]) * b[1] - (r[1] - p[1]) * b[0]) / (a[0] * b[1] - a[1] * b[0]); return [p[0] + t * a[0], p[1] + t * a[1]]; };
  const area = (a, b, e) => Math.abs((b[0] - a[0]) * (e[1] - a[1]) - (b[1] - a[1]) * (e[0] - a[0])) / 2, third = (p, q) => [p[0] + (q[0] - p[0]) / 3, p[1] + (q[1] - p[1]) / 3];
  for (const [A, B, C] of [T, [[0, 0], [3, 0], [0, 3]]]) {
    const D = third(B, C), E = third(C, A), F = third(A, B), P = [cut(A, D, B, E), cut(B, E, C, F), cut(C, F, A, D)];
    close(area(...P) / area(A, B, C), 1 / 7);
    if (A[0] === 0 && B[0] === 3) assert(same(P[0], [12 / 7, 6 / 7]) && same(P[1], [3 / 7, 12 / 7]) && same(P[2], [6 / 7, 3 / 7]));
  }
  assert(same(cut([0, 0], [1, 1], [2, 0], [0, 1]), [2 / 3, 2 / 3]));
  let m = [0, 0, 0];
  const N = 1200;
  for (let i = 0; i < N; i++) for (let j = 0; j < N; j++) { const x = (2 * (i + 0.5)) / N, y = (j + 0.5) / N; if (x < 2 - y) m = [m[0] + x, m[1] + y, m[2] + 1]; }
  close(m[0] / m[2], 7 / 9, 1e-3), close(m[1] / m[2], 4 / 9, 1e-3);
}
// averages: which rule fits which change
{
  const ok = Object.values(X.means).map((M) => Object.values(X.scales).map((s) => range(200).every(() => { const x = 9 * rnd(), y = 9 * rnd(); return Math.abs(M.f(s.f(x), s.f(y)) - s.f(M.f(x, y))) < 1e-9; })));
  assert.deepEqual(ok, [[true, true, false], [true, false, true], [true, true, false], [true, true, true]]);
}
// orders and rearrangements
{
  const P = orders(3), still = (act) => P.map((g) => P.filter((x) => String(act(g, x)) === String(x)).length).sort().join();
  assert.equal(still(X.rename), "0,0,0,0,0,6");
  assert.equal(still(X.conjugate), "2,2,2,3,3,6");
}
// maps and marked trees, all of them up to five points
for (const n of [1, 2, 3, 4, 5]) {
  const seen = new Set();
  for (let s = 0; s < n ** n; s++) {
    const f = range(n).map((i) => Math.floor(s / n ** i) % n), t = X.toTree(f);
    assert.equal(t.lines.length, n - 1);
    seen.add([t.way[0], t.way.at(-1), ...t.lines.map((l) => [...l].sort()).sort()].join(" "));
    assert.deepEqual(X.toMap(n, t.lines, t.way[0], t.way.at(-1)), f);
  }
  assert.equal(seen.size, n ** n);
}
// peeling a tree leaves one point or one line, and every change of names that keeps the tree keeps it too
for (let k = 0; k < 300; k++) {
  const n = 1 + int(7), lines = range(n).slice(1).map((i) => [int(i), i]);
  const peel = (ls) => { let left = new Set(range(n)); while (left.size > 2) { const d = (x) => ls.filter(([a, b]) => (a === x && left.has(b)) || (b === x && left.has(a))).length; left = new Set([...left].filter((x) => d(x) > 1)); } return [...left].sort(); };
  const M = peel(lines), g = orders(n)[int(orders(n).length)];
  assert(M.length === 1 || (M.length === 2 && lines.some((l) => String([...l].sort()) === String(M))));
  assert.deepEqual(peel(lines.map(([a, b]) => [g[a], g[b]])), M.map((x) => g[x]).sort());
}
// blind rules one after the other
assert.equal(["a", "b", "c"].map((_, i) => ["a", "b", "c"][[1, 0, 2][[0, 2, 1][i]]]).join(""), "bca");
// the race
{
  close(X.rounds(2), 2), close(X.rounds(3), 7 / 3);
  for (const n of [2, 5]) {
    let all = 0;
    for (let k = 0; k < 20000; k++) for (let on = Array(n).fill(true); on.filter(Boolean).length > 1; all++) on = X.toss(on, () => rnd() < 0.5).on;
    close(all / 20000, X.rounds(n), 0.06);
  }
}
// the problems
{
  for (let k = 0; k < 300; k++) {
    const a = 1 + int(5), b = 1 + int(5), R = range(a).map(() => range(b).map(() => int(20)).sort((x, y) => x - y)), C = range(b).map((j) => R.map((r) => r[j]).sort((x, y) => x - y));
    assert(range(a).every((i) => sorted(C.map((c) => c[i]))));
  }
  close(Math.PI / (3 * Math.sqrt(3)), 0.6046, 1e-4);
  // coloured rings: the lists seen by the computers are different exactly if no turn leaves the ring unchanged
  for (let n = 2; n < 9; n++) for (const c of X.bits(n)) {
    const see = range(n).map((i) => range(n).map((j) => c[(i + j) % n]).join("")), still = range(n).slice(1).some((d) => c.every((x, i) => x === c[(i + d) % n]));
    assert.equal(new Set(see).size === n, !still);
  }
}
console.log("same-everywhere: all right");
