// By numbers: what the pieces and the text say.
import assert from "node:assert/strict";
import * as X from "./math.js";
const near = (a, b, e = 1e-9) => assert(Math.abs(a - b) <= e * Math.max(1, Math.abs(a), Math.abs(b)), `${a} is not ${b}`);
const same = (a, b) => assert.equal(a + 0, b + 0); // 0 and -0 are the same here
const rnd = (n) => Math.floor(Math.random() * (2 * n + 1)) - n;
const square = (n, k = 4) => Array.from({ length: n }, () => Array.from({ length: n }, () => rnd(k)));

// the walker's sum does not depend on the place, and it counts every crumb correctly
{
  const field = [[1, 1], [6, 0], [8, 3], [5, 3], [6, 6], [2, 5]];
  const inside = ([x, y]) => field.reduce((c, [a, b], i) => {
    const [p, q] = field[(i + 1) % field.length];
    return b > y !== q > y && x < ((p - a) * (y - b)) / (q - b) + a ? !c : c;
  }, false);
  for (let k = 0; k < 300; k++) {
    const o = [Math.random() * 20 - 6, Math.random() * 20 - 6];
    near(X.triangles(o, field).reduce((a, b) => a + b, 0), X.area(field));
    const x = [Math.random() * 10 - 1, Math.random() * 8 - 1];
    const seen = field.reduce((s, p, i) => {
      const q = field[(i + 1) % field.length], t = [o, p, q].map((v) => X.plus(v, x, -1));
      const d = t.map((v, j) => X.det2(v, t[(j + 1) % 3]));
      return d.every((v) => v > 0) ? s + 1 : d.every((v) => v < 0) ? s - 1 : s;
    }, 0);
    assert.equal(seen, inside(x) ? 1 : 0);
  }
  assert(!X.meets(field) && X.meets([[0, 0], [2, 2], [2, 0], [0, 2]]) && X.meets([[0, 0], [4, 0], [2, 0], [2, 2]]));
}
assert.equal(X.det2([3, 1], [1, 2]), 5);

// kicks towards the sun keep the area, and others do not
{
  let s = { x: [3, 0], v: [0, 1] };
  for (let k = 0; k < 30; k++) {
    s = X.go(X.kick(s, Math.random() - 0.3));
    near(X.det2(s.x, s.v), 3, 1e-6);
  }
  const t = X.kick({ x: [3, 1], v: [0, 1] }, 0.1, 0.1);
  assert(Math.abs(X.det2(t.x, t.v) - 3) > 0.1);
}

// strings
for (let n = 1; n < 7; n++)
  for (const s of X.orders(n)) {
    const c = X.crossings(s).length;
    assert.equal(X.crossings(X.turned(s)).length, c);
    for (let i = 0; i < n; i++) for (let j = i + 1; j < n; j++) {
      const t = [...s];
      [t[i], t[j]] = [t[j], t[i]];
      assert.equal(Math.abs(X.crossings(t).length - c) % 2, 1);
    }
  }
assert.equal(X.orders(3).length, 6);
assert.equal(X.orders(10 - 3).length * 8 * 9 * 10, 3628800);
for (let k = 0; k < 60; k++) {
  const a = square(4), b = square(4);
  same(X.det(X.flip(a)), X.det(a));
  same(X.det(X.times(a, b)), X.det(a) * X.det(b));
  same(X.det(a.map((r) => [r[0], r[1], r[0], r[3]])) + 0, 0);
  const slid = a.map((r) => [r[0], r[1] + 3 * r[0], r[2], r[3]]);
  same(X.det(slid), X.det(a));
  // one arrow at a time: the trace
  const col = (m, i, v) => m.map((r, y) => r.map((x, j) => (j === i ? v[y] : x)));
  const sum = [0, 1, 2, 3].reduce((s, i) => s + X.det(col(b, i, X.times(a, b.map((r) => [r[i]])).map((r) => r[0]))), 0);
  same(sum, [0, 1, 2, 3].reduce((s, i) => s + a[i][i], 0) * X.det(b));
  // the right side in the place of a column
  const x = [rnd(4), rnd(4), rnd(4), rnd(4)], right = X.times(a, x.map((v) => [v])).map((r) => r[0]);
  x.forEach((v, i) => same(X.det(col(a, i, right)) - v * X.det(a), 0));
}
same(X.det(X.flip([[1, 2, 1], [2, 5, 4], [1, 4, 8]])), 3);
for (let k = 0, a = 1, b = 1; k < 12; k++, [a, b] = [a + 2 * b, a + b]) assert.equal(a * a - 2 * b * b, k % 2 ? 1 : -1);

// kinds of dots
for (let k = 0; k < 400; k++) {
  const a = [rnd(6), rnd(6)], b = [rnd(6), rnd(6)], A = Math.abs(X.det2(a, b));
  if (!A) continue;
  const t = X.tile(a, b);
  assert.equal(t.length, A);
  t.forEach((p, i) => t.forEach((q, j) => assert.equal(X.sameKind(p, q, a, b), i === j)));
  const p = [rnd(9), rnd(9)];
  assert.equal(t.filter((q) => X.sameKind(p, q, a, b)).length, 1);
  assert(X.sameKind(X.plus(p, a), p, a, b) && X.sameKind(X.plus(p, b), p, a, b));
}
// an empty triangle has the area 1/2
for (let k = 0; k < 3000; k++) {
  const p = [rnd(5), rnd(5)], q = [rnd(5), rnd(5)], A = X.det2(p, q);
  if (!A) continue;
  let dots = 0;
  for (let x = -5; x <= 5; x++) for (let y = -5; y <= 5; y++) {
    const s = X.det2([x, y], q) / A, t = X.det2(p, [x, y]) / A;
    dots += s >= 0 && t >= 0 && s + t <= 1 + 1e-12;
  }
  if (dots === 3) assert.equal(Math.abs(A), 1);
}
// the pyramid in space is empty, and its box has the volume r
for (let r = 1; r < 9; r++) {
  same(X.det([[1, 0, 1], [0, 1, 1], [0, 0, r]]), r);
  let dots = 0;
  for (let x = 0; x <= 1; x++) for (let y = 0; y <= 1; y++) for (let z = 0; z <= r; z++) dots += x * r - z >= 0 && y * r - z >= 0 && x * r + y * r - z <= r;
  assert.equal(dots, 4);
}

// two walkers: 175 pairs do not meet, and exchanging the tails is a pairing
{
  const from = [[0, 1], [1, 0]], to = [[3, 4], [4, 3]];
  const all = (i, j) => X.ways(to[j][0] - from[i][0], to[j][1] - from[i][1]).map((steps) => ({ from: from[i], steps }));
  assert.deepEqual([all(0, 0).length, all(0, 1).length, all(1, 0).length, all(1, 1).length], [20, 15, 15, 20]);
  let free = 0;
  const seen = new Set();
  for (const p of all(0, 0)) for (const q of all(1, 1)) {
    if (X.meeting(p, q) < 0) { free++; continue; }
    const [a, b] = X.tails(p, q), [c, d] = X.tails(a, b);
    assert.deepEqual(X.places(a.from, a.steps).at(-1), to[1]);
    assert(c.steps === p.steps && d.steps === q.steps);
    seen.add(`${a.steps} ${b.steps}`);
  }
  assert.equal(free, 175);
  assert.equal(seen.size, 225);
  for (const p of all(0, 1)) for (const q of all(1, 0)) assert(X.meeting(p, q) >= 0);
}
// piles
{
  const c = [[20, 15, 6], [15, 20, 15], [6, 15, 20]], all = X.piles(3);
  same(X.det(c), 980);
  assert.equal(all.length, 980);
  const seen = new Set();
  for (const h of all) {
    assert.equal(X.faces(h).length, 27);
    const l = [0, 1, 2].map((k) => X.layer(h, k));
    l.forEach((w, k) => {
      assert.deepEqual(w.map((p) => p[0]), [-3, -2, -1, 0, 1, 2, 3]);
      near(w[0][1], k - 1); near(w[6][1], k - 1);
      w.forEach((p, i) => i && near(Math.abs(p[1] - w[i - 1][1]), 0.5));
      if (k) w.forEach((p, i) => assert(p[1] - l[k - 1][i][1] >= 1 - 1e-9));
    });
    seen.add(JSON.stringify(l));
    const i = Math.floor(Math.random() * 3), j = Math.floor(Math.random() * 3), g = X.pressed(h, i, j);
    assert(g.every((r, a) => r.every((v, b) => v >= 0 && v <= 3 && (!a || v <= g[a - 1][b]) && (!b || v <= r[b - 1]))));
  }
  assert.equal(seen.size, 980);
}

// shadows
for (let k = 0; k < 60; k++) {
  const a = square(4).slice(0, 2), b = square(4).slice(0, 2), S = X.choices(4, 2), cut = (m, s) => m.map((r) => s.map((i) => r[i]));
  same(X.det(X.times(a, X.flip(b))), S.reduce((t, s) => t + X.det(cut(a, s)) * X.det(cut(b, s)), 0));
}
// trees
{
  const { towns, roads } = X.house, m = X.table(towns, roads);
  let trees = 0;
  for (const c of X.choices(roads.length, towns - 1)) {
    const d = X.shadow(towns, roads, c), t = !X.round(towns, c.map((i) => roads[i]));
    assert.equal(Math.abs(d), t ? 1 : 0);
    trees += t;
  }
  assert.equal(trees, 11);
  assert.equal(X.choices(roads.length, towns - 1).length, 15);
  same(X.det(X.times(m, X.flip(m))), 11);
  for (let n = 2; n < 8; n++) same(X.det(Array.from({ length: n - 1 }, (_, i) => Array.from({ length: n - 1 }, (_, j) => (i === j ? n - 1 : -1)))), n ** (n - 2));
}

// what one number cannot say
same(X.det([[1, 1], [1, 1]], true), 2);
same(X.det([[2, 2], [2, 2]], true), 8);
same(X.det([[1, 0], [1, 0]], true), 0);
{
  const f = Array.from({ length: 25 }, (_, i) => i + 1).reduce((a, b) => a * b, 1), years = f / 1e9 / 3.156e7;
  assert(years > 4.8e8 && years < 5e8);
  let work = 0;
  for (let k = 25; k > 1; k--) work += (k - 1) * k; // for each of the k - 1 columns behind: one division, k - 1 multiplications
  assert(work + 24 < 6000);
  const big = [[1, 0, 0, 0], [0, 0, 1, 0], [0, 1, 0, 0], [0, 0, 0, 1]], [A, B, C, D] = [[[1, 0], [0, 0]], [[0, 0], [1, 0]], [[0, 1], [0, 0]], [[0, 0], [0, 1]]];
  same(X.det(big), -1);
  const ad = X.times(A, D), bc = X.times(B, C);
  assert.deepEqual(ad, [[0, 0], [0, 0]]);
  same(X.det(ad.map((r, i) => r.map((v, j) => v - bc[i][j]))) + 0, 0);
  assert.deepEqual(big.slice(0, 2).map((r) => r.slice(2)), B);
  assert.deepEqual(big.slice(2).map((r) => r.slice(0, 2)), C);
}
// Fibonacci, powers, arches, the largest box
{
  const F = [0, 1, 1];
  for (let k = 3; k < 30; k++) F.push(F[k - 1] + F[k - 2]);
  for (let k = 2; k < 28; k++) assert.equal(Math.abs(F[k - 1] * F[k + 1] - F[k] ** 2), 1);
  for (const [a, b] of [[3, 2], [-1, 1], [5, -1]]) {
    const u = [2, 7];
    for (let k = 2; k < 9; k++) u.push(a * u[k - 1] + b * u[k - 2]);
    for (let k = 2; k < 8; k++) assert.equal(u[k - 1] * u[k + 1] - u[k] ** 2, -b * (u[k - 2] * u[k] - u[k - 1] ** 2));
  }
  const x = [2, -1, 3, 7], v = X.det(x.map((a) => [1, a, a * a, a ** 3]));
  assert.equal(v, x.reduce((p, a, i) => x.slice(i + 1).reduce((q, b) => q * (b - a), p), 1));
  const C = [1];
  for (let k = 0; k < 12; k++) C.push(C.reduce((s, c, i) => s + c * C[k - i], 0));
  assert.deepEqual(C.slice(0, 6), [1, 1, 2, 5, 14, 42]);
  for (let n = 1; n < 7; n++) same(X.det(Array.from({ length: n }, (_, i) => Array.from({ length: n }, (_, j) => C[i + j]))), 1);
  assert.equal(Math.abs(X.det([[1, 1, 1, 1], [1, -1, 1, -1], [1, 1, -1, -1], [1, -1, -1, 1]])), 16);
}
