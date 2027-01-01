// By numbers: what the pieces and the text say.
import assert from "node:assert/strict";
import * as X from "./math.js";
const close = (a, b, e = 1e-9) => assert(Math.abs(a - b) < e, `${a} is not ${b}`), same = (p, q, e = 1e-9) => p.forEach((x, i) => close(x, q[i], e));
const random = X.dice(5), pt = () => [random() - 0.5, random() - 0.5], dot = (u, v) => u.reduce((s, x, i) => s + x * v[i], 0);

for (let k = 0; k < 200; k++) {
  const [A, B, C, D, E, Q] = Array.from({ length: 6 }, pt), F = X.sum([1, -1, 1], [A, B, C]);
  // the frog
  same(X.way(Q, [A, B, C], 6)[6], Q), same(X.way(Q, [A, B, C], 3)[3], X.jump(Q, F)), same(X.way(Q, [A, B, C, F], 4)[4], Q);
  same(X.way(Q, [A, B, C, D], 4)[4], X.sum([1, -2, 2, -2, 2], [Q, A, B, C, D]));
  const start = X.sum([1, -1, 1, -1, 1], [A, B, C, D, E]), five = X.way(start, [A, B, C, D, E], 5);
  same(five[5], start), same(X.sum([0.5, 0.5], [five[1], five[2]]), B);
  // weights
  const w = X.names(Q, [A, B, C]);
  close(w[0] + w[1] + w[2], 1, 1e-6), same(X.sum(w, [A, B, C]), Q, 1e-6);
  // a triangle round the circle with the radius 1: the tangents from the corners
  const a = 0.1 + 0.7 * random(), b = 0.1 + 0.7 * random(), c = Math.PI / 2 - a - b;
  if (c > 0.05) {
    const t = [a, b, c].map((x) => 1 / Math.tan(x));
    close(t[0] + t[1] + t[2], t[0] * t[1] * t[2], 1e-6), assert(t[0] + t[1] + t[2] >= 3 * Math.sqrt(3) - 1e-9);
  }
  // the ellipse in the piece touches the sides and has the area that the piece says
  const n = [random() / 2, random() / 2];
  n.push(1 - n[0] - n[1]);
  if (n.every((x) => x > 0.01 && x < 0.49) && Math.abs(X.area(A, B, C)) > 0.01) {
    const e = X.inside(n, [A, B, C]), low = [9, 9, 9];
    same(e.c, X.sum(n, [A, B, C]), 1e-6);
    close((Math.PI * Math.abs(e.u[0] * e.v[1] - e.u[1] * e.v[0])) / Math.abs(X.area(A, B, C)), e.part, 1e-6);
    assert(e.part <= Math.PI / (3 * Math.sqrt(3)) + 1e-12);
    for (let i = 0; i < 2000; i++) X.names(X.point(e, (i * Math.PI) / 1000), [A, B, C]).forEach((x, j) => (low[j] = Math.min(low[j], x)));
    low.forEach((x) => close(x, 0, 1e-4));
  }
}
close(X.inside([1 / 3, 1 / 3, 1 / 3], [[0, 0], [1, 0], [0, 1]]).part, Math.PI / (3 * Math.sqrt(3)));
assert(Math.PI / (3 * Math.sqrt(3)) > 0.6 && Math.PI / (3 * Math.sqrt(3)) < 0.61);

// jugs: both ways of the text, and every amount
const walk = (row, sizes) => row.slice(1).forEach((s, i) => assert([0, 1, 2].some((a) => [0, 1, 2].some((b) => a !== b && String(X.pour(row[i], sizes, a, b)) === String(s))), `${row[i]} to ${s}`));
walk([[8, 0, 0], [3, 5, 0], [3, 2, 3], [6, 2, 0], [6, 0, 2], [1, 5, 2], [1, 4, 3], [4, 4, 0]], [8, 5, 3]);
walk([[8, 0, 0], [5, 0, 3], [5, 3, 0], [2, 3, 3], [2, 5, 1], [7, 0, 1], [7, 1, 0], [4, 1, 3], [4, 4, 0]], [8, 5, 3]);
const gcd = (a, b) => (b ? gcd(b, a % b) : a);
for (let p = 1; p <= 12; p++) for (let q = 1; q <= p; q++) {
  const sizes = [p + q, p, q], seen = new Map([[String([p + q, 0, 0]), 0]]), list = [[p + q, 0, 0]], got = new Set();
  for (const s of list) {
    s.forEach((x) => got.add(x));
    for (let a = 0; a < 3; a++) for (let b = 0; b < 3; b++) if (a !== b) {
      const t = X.pour(s, sizes, a, b);
      if (!seen.has(String(t))) seen.set(String(t), seen.get(String(s)) + 1), list.push(t);
    }
  }
  const g = gcd(p, q);
  for (let x = 1; x <= p + q; x++) assert.equal(got.has(x), x % g === 0, `${p} ${q} ${x}`);
  if (p === 5 && q === 3) assert.equal(seen.get("4,4,0"), 7);
}

// the cube: the light, the edge and the rule of Gauss
for (let k = 0; k < 200; k++) {
  const arms = [pt(), pt(), pt()], { edge, slant, square } = X.cube(arms), u = arms.map((a) => a[0]), v = arms.map((a) => a[1]);
  const kk = [u[1] * v[2] - u[2] * v[1], u[2] * v[0] - u[0] * v[2], u[0] * v[1] - u[1] * v[0]], n = Math.hypot(...kk), d = kk.map((x) => x / n);
  // look for a plane E, upright m, on which M divides all lengths by one number: m is the light tilted by the slant
  let best = 9;
  for (let i = 0; i < 7200; i++) {
    const t = (i * Math.PI) / 3600, h = Math.abs(d[0]) < 0.8 ? [1, 0, 0] : [0, 1, 0], x1 = [d[1] * h[2] - d[2] * h[1], d[2] * h[0] - d[0] * h[2], d[0] * h[1] - d[1] * h[0]], l = Math.hypot(...x1), e1 = x1.map((x) => x / l), e2 = [d[1] * e1[2] - d[2] * e1[1], d[2] * e1[0] - d[0] * e1[2], d[0] * e1[1] - d[1] * e1[0]];
    const dir = e1.map((x, j) => x * Math.cos(t) + e2[j] * Math.sin(t)), other = e1.map((x, j) => -x * Math.sin(t) + e2[j] * Math.cos(t)), s = (slant * Math.PI) / 180;
    const f1 = other, f2 = dir.map((x, j) => x * Math.cos(s) + d[j] * Math.sin(s)); // a frame of E
    const a = [dot(u, f1), dot(v, f1)], b = [dot(u, f2), dot(v, f2)];
    best = Math.min(best, Math.abs(Math.hypot(...a) - edge) + Math.abs(Math.hypot(...b) - edge) + Math.abs(dot(a, b)));
  }
  assert(best < 2e-3, `no plane: ${best}`);
  const q = X.cube(X.upright(random, 2));
  same(q.square, [0, 0]), close(q.edge, 2, 1e-6), assert(q.slant < 1e-3 * 60);
  const z = arms.reduce(([x, y], [a, b]) => [x + a * a - b * b, y + 2 * a * b], [0, 0]);
  same(square, z);
}

// the drifting scale
const orders = (n) => Array.from({ length: 2 ** n }, (_, m) => Array.from({ length: n }, (_, i) => ((m >> i) & 1 ? "A" : "B")).join("")).filter((o) => o.split("A").length - 1 === n / 2);
assert.deepEqual(orders(4).filter((o) => Math.abs(X.weigh(o, 3, 1) - 3) < 1e-9).sort(), ["ABBA", "BAAB"]), close(X.weigh("ABAB", 3, 2), 1);
assert.equal(orders(6).filter((o) => Math.abs(X.weigh(o, 3, 1) - 3) < 1e-9).length, 0);
for (let n = 2; n < 9; n++) {
  const c = [1];
  for (let i = 1; i < n; i++) c.push((c[i - 1] * (n - i)) / i);
  for (let d = 0; d < n; d++) {
    const r = c.reduce((s, x, i) => s + (-1) ** i * x * ((i % 2 ? 4 : 11) + (i + 1) ** d), 0);
    assert.equal(Math.abs(r - 2 ** (n - 2) * 7) < 1e-6, d <= n - 2);
  }
}

// five corners
for (let k = 0; k < 100; k++) for (const s of [1, 2]) {
  const t = [pt(), pt(), pt()];
  if (Math.abs(X.area(...t)) < 0.02) continue;
  const r = X.ring(t, s), P = r.corners;
  same(X.ring(P.slice(1, 4), s).corners[4], P[0], 1e-6), same(X.sum([0.2, 0.2, 0.2, 0.2, 0.2], P), r.c, 1e-6);
  P.forEach((p, i) => same(X.point(r, ((i - 1) * 2 * Math.PI * s) / 5), p, 1e-6));
  // each diagonal is parallel to a side, with the ratio of the text
  const g = s === 1 ? (1 + Math.sqrt(5)) / 2 : (1 - Math.sqrt(5)) / 2;
  for (let i = 0; i < 5; i++) same(X.sum([1, -1], [P[(i + 2) % 5], P[(i + 4) % 5]]), X.sum([g, -g], [P[(i + 1) % 5], P[i]]), 1e-6);
}
for (const x of [0.3, 2, -5]) {
  let y = x;
  for (let i = 0; i < 5; i++) y = 1 + 1 / y;
  close(y, (8 * x + 5) / (5 * x + 3));
}

// the plane with nine points
let triangles = 0;
for (const a of X.all) for (const b of X.all) for (const c of X.all) {
  if (X.inLine(a, b, c)) continue;
  triangles++;
  const m = X.medians([a, b, c]);
  assert.equal(new Set(m.flat().map(String)).size, 9);
  m.forEach(([p, q, r]) => assert(X.equal(X.nine([-1, -1], [p, q]), r)));
}
assert.equal(triangles, 9 * 8 * 6);
// halves of a side: the middle is at the same arrow from both ends
for (const a of X.all) for (const b of X.all) assert(X.equal(X.nine([1, -1], [X.third(a, b), a]), X.nine([1, -1], [b, X.third(a, b)])));
// slices of the parabola
const slice = (s, w) => { let t = 0; for (let i = 0; i < 2000; i++) { const x = s + (w * (i + 0.5)) / 2000; t += ((2 * s + w) * (x - s) + s * s - x * x) * (w / 2000); } return t; };
close(slice(-3, 2), slice(5, 2), 1e-6);
