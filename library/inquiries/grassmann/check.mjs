// Tests the mathematics of the pieces and, by numbers, the claims of the text that a computer can test.
import assert from "node:assert/strict";
import * as X from "./math.js";

const { range, dot, add, times, cross, size, row, velocity, solve, det, kind, edges } = X;
let seed = 11;
const any = () => ((seed = (seed * 48271) % 2147483647) % 2001) / 200 - 5;
const vec = () => [any(), any(), any()];
const zero = (x, e = 1e-6) => assert(Math.abs(x) < e, String(x));

// a rod, a motion, and what they say to each other
for (const _ of range(50)) {
  const a = vec(), d = vec(), m = [...vec(), ...vec()], c = vec(), w = vec();
  zero(dot(row(a, d), m) - dot(d, velocity(m, a)));
  range(6).forEach((i) => zero(row(add(a, d, 2.5), d)[i] - row(a, d)[i]));
  // the turn about the line through c in the direction w has the numbers of the rod there
  const turn = [...w, ...cross(c, w)];
  zero(size(velocity(turn, add(c, w, 3))));
  // meeting and parallel lines are not noticed, others are
  zero(dot(row(add(c, w, 1.7), d), turn));
  zero(dot(row(a, w), turn));
  zero(dot(row(a, d), turn) - det([d, w, add(a, c, -1)]));
  // every motion with w other than 0 is a screw about its axis
  const h = X.pitch(m), g = X.axis(m);
  zero(size(add(velocity(m, add(g, m.slice(0, 3), any())), times(h, m.slice(0, 3)), -1)));
}
// two turns: the sum is a turn, a shift or 0 exactly if the lines meet or are parallel; here they do not
const sum = add([1, 0, 0, 0, 0, 0], [0, 1, 0, ...cross([0, 0, 1], [0, 1, 0])]);
assert.deepEqual(sum.map((x) => x + 0), [1, 1, 0, -1, 0, 0]);
assert.equal(X.pitch(sum), -0.5);

// the cube: all choices of edges
const choose = (n, k, from = 0) => (k ? range(n).slice(from).flatMap((i) => choose(n, k - 1, i + 1).map((l) => [i, ...l])) : [[]]);
const six = choose(12, 6), count = { held: 0, turn: 0, shift: 0, screw: 0, more: 0 };
assert.equal(six.length, 924);
for (const s of six) {
  const { rank, left } = solve(s.map((i) => edges[i].row));
  assert.equal(rank === 6, Math.abs(det(s.map((i) => edges[i].row))) > 1e-9);
  if (rank === 6) count.held++;
  else if (left.length > 1) {
    // with several motions left there is a turn or a shift among them
    count.more++;
    const [p, q] = left, f = (a, b) => dot(a.slice(0, 3), b.slice(3));
    const [A, B, C] = [f(p, p), f(p, q) + f(q, p), f(q, q)];
    assert(B * B - 4 * A * C >= -1e-9);
  } else count[kind(left[0])]++;
}
assert.deepEqual(count, { held: 500, turn: 328, shift: 72, screw: 12, more: 12 });
assert.equal(count.turn + count.shift + count.more, 412);
for (const s of choose(12, 9)) assert.equal(solve(s.map((i) => edges[i].row)).rank, 6);
assert(choose(12, 8).some((s) => solve(s.map((i) => edges[i].row)).rank < 6));
// three, two, one: held exactly if the two rods in the direction y differ in z
const from = (k, l) => edges.filter((e) => e.k === k && l.some((p) => p.join() === e.a.filter((_, i) => i !== k).join())).map((e) => e.row);
const square = [[0, 0], [1, 0], [0, 1], [1, 1]];
for (const x of choose(4, 3)) for (const y of choose(4, 2)) for (const z of range(4)) {
  const r = solve([...from(0, x.map((i) => square[i])), ...from(1, y.map((i) => square[i])), ...from(2, [square[z]])]).rank;
  assert.equal(r === 6, square[y[0]][1] !== square[y[1]][1]);
}
// the block that turns about one of its rods, and the one that screws
const turning = solve([...from(0, [[0, 0], [0, 1], [1, 0]]), ...from(1, [[0, 0], [1, 0]]), ...from(2, [[0, 0]])]).left;
assert.equal(turning.length, 1);
assert.deepEqual(times(1 / turning[0][0], turning[0]).map((x) => x + 0), [1, 0, 0, 0, 0, 0]);
const screwing = solve([...from(0, [[0, 0], [0, 1]]), ...from(1, [[0, 0], [1, 1]]), ...from(2, [[0, 1], [1, 1]])]).left;
assert.equal(screwing.length, 1);
const S = times(1 / screwing[0][0], screwing[0]).map((x) => x + 0);
assert.deepEqual(S, [1, 0, 1, 0, 0, -1]);
assert.equal(X.pitch(S), -0.5);
assert.deepEqual(X.axis(S).map((x) => x + 0), [0, 0.5, 0]);
for (const _ of range(9)) {
  const [x, y, z] = vec(), v = velocity(S, [x, y, z]);
  [-y, x - z, y - 1].forEach((q, i) => zero(v[i] - q));
}
// the twelve blocks that only screw: six axes, and two senses on each
const twelve = six.map((s) => solve(s.map((i) => edges[i].row)).left).filter((l) => l.length === 1 && kind(l[0]) === "screw").map((l) => l[0]);
const names = new Set(twelve.map((m) => {
  const c = X.axis(m), w = m.slice(0, 3), d = add([0.5, 0.5, 0.5], c, -1), k = w.find((x) => Math.abs(x) > 1e-9);
  zero(size(cross(d, w)));
  zero(Math.abs(X.pitch(m)) - 0.5);
  assert.equal(w.filter((x) => Math.abs(x) > 1e-9).length, 2);
  return `${times(1 / k, w).map((x) => Math.round(x))} ${X.pitch(m) > 0}`;
}));
assert.equal(names.size, 12);
// and one block up to the 48 symmetries of the cube
{
  const key = (p, q) => [p.join(), q.join()].sort().join("|"), at = new Map(edges.map((e, i) => [key(e.a, add(e.a, e.d)), i])), orbit = new Set();
  const start = [[0, [0, 0, 0]], [0, [0, 0, 1]], [1, [0, 0, 0]], [1, [1, 0, 1]], [2, [0, 1, 0]], [2, [1, 1, 0]]].map(([k, a]) => edges.find((e) => e.k === k && e.a.join() === a.join()));
  for (const p of [[0, 1, 2], [0, 2, 1], [1, 0, 2], [1, 2, 0], [2, 0, 1], [2, 1, 0]]) for (const f of X.corners) {
    const go = (x) => p.map((q, i) => (f[i] ? 1 - x[q] : x[q]));
    orbit.add(start.map((e) => at.get(key(go(e.a), go(add(e.a, e.d))))).sort((a, b) => a - b).join());
  }
  const all = six.filter((s) => {
    const { left } = solve(s.map((i) => edges[i].row));
    return left.length === 1 && kind(left[0]) === "screw";
  }).map((s) => s.join());
  assert.deepEqual([...orbit].sort(), all.sort());
}
// the block that goes on with its screw begins with the velocity of the motion
for (const _ of range(9)) {
  const x = vec(), e = 1e-4, v = times(1 / (2 * e), add(X.along(x, (e * 180) / Math.PI), X.along(x, (-e * 180) / Math.PI), -1));
  zero(size(add(v, times(Math.SQRT1_2, velocity(S, x)), -1)));
  zero(size(add(X.along(x, 0), x, -1)));
}
// the three planes
assert.equal(solve([...from(0, [[0, 0], [1, 0]]), ...from(1, [[0, 0], [0, 1]]), ...from(2, [[0, 0], [1, 0]])]).rank, 6);

// four rods
for (const k of range(41)) {
  const c = k / 8 - 1, rods = X.fourRods(c), rows = rods.map(([a, d]) => row(a, d)), { rank, left } = solve(rows), l = X.common(c);
  assert.equal(rank, 4);
  assert.equal(l.length, c < 0 || c > 2 ? 2 : c === 0 || c === 2 ? 1 : 0);
  for (const [a, b] of l) {
    const d = [-a, b, 1], turn = [...d, ...cross([a, 0, 0], d)];
    rows.forEach((r) => zero(dot(r, turn)));
    zero(a + b - 2 * c);
    zero(a * b - 2 * c);
  }
  const f = (a, b) => dot(a.slice(0, 3), b.slice(3)), [p, q] = left, D = (f(p, q) + f(q, p)) ** 2 - 4 * f(p, p) * f(q, q);
  assert.equal(Math.abs(D) < 1e-9 ? 1 : D > 0 ? 2 : 0, l.length);
}
assert.deepEqual(X.common(9 / 4), [[3, 1.5], [1.5, 3]]);
for (const _ of range(9)) {
  const p = any(), q = any(), m = [p, q, (q - p) / 2, 0, p, q - p];
  X.fourRods(1).forEach(([a, d]) => zero(dot(row(a, d), m)));
  zero(row([1, 0, 0.5], [1, -1, 0]).reduce((s, x, i) => s + x * m[i], 0));
  zero(dot(m.slice(0, 3), m.slice(3)) - (p * p + q * q) / 2);
}

// two rods through a point, two in a plane with it: all motions that are left are turns
{
  const { rank, left } = solve([row([0, 0, 0], [0, 0, 1]), row([0, 0, 0], [1, 2, 1]), row([1, 0, 0], [0, 1, 0]), row([0, 1, 0], [1, 0, 0])]);
  assert.equal(rank, 4);
  for (const [p, q] of [[1, 0], [0, 1], [2, -3]]) assert.equal(kind(add(times(p, left[0]), left[1], q)), "turn");
}

// four parallel legs: the forces 1, -1, 1, -1 have no effect
const legs = [[0, 0], [1, 0], [1, 1], [0, 1]].map(([x, y]) => row([x, y, 0], [0, 0, 1]));
assert(range(6).every((i) => legs[0][i] - legs[1][i] + legs[2][i] - legs[3][i] === 0));
assert.equal(solve(legs).rank, 3);

// at the quarter turn: a turn to the left and a sinking with the speed rs / 2h
for (const [r, h] of [[0.7, 1], [1.6, 0.4], [1, 3]]) X.rodsOf(X.platform(90, r, h)).forEach(([p, q]) => zero(dot(row(q, add(p, q, -1)), [0, 0, 1, 0, 0, -r / (2 * h)])));
// a weight on four legs, with positive shares
for (const [x, y] of [[0.5, 0.5], [0.4, 0.7]]) {
  const f = [(1 - x) * (1 - y), x * (1 - y), x * y, (1 - x) * y], sum = legs.reduce((s, l, i) => add(s, l, f[i]), Array(6).fill(0));
  assert(f.every((q) => q > 0));
  zero(size(add(sum, row([x, y, 0], [0, 0, 1]), -1)));
}
// the platform: the determinant and the four planes vanish together, for any triangles
for (const _ of range(60)) {
  const p = { A: range(3).map(vec), B: range(3).map(vec) }, q = X.loose(p), e = X.criterion(X.table(p));
  zero(q + e, 1e-6 * (1 + Math.abs(e)));
  zero(det(X.table(p)) - e, 1e-6 * (1 + Math.abs(e)));
  // move B_3 on a straight line until the platform is loose: both change sign at the same place
  const at = (s) => ({ A: p.A, B: [p.B[0], p.B[1], add(p.B[2], [1, 2, -1], s)] }), G = (s) => X.criterion(X.table(at(s))), F = (s) => X.loose(at(s));
  let lo = -9, hi = 9;
  if (G(lo) * G(hi) < 0) {
    for (const _ of range(90)) {
      const m = (lo + hi) / 2;
      if (G(lo) * G(m) <= 0) hi = m;
      else lo = m;
    }
    zero(F(lo), 1e-6 * Math.max(...range(19).map((i) => Math.abs(F(i - 9)))));
  }
}
for (const d of range(72)) for (const [r, h] of [[0.7, 1], [1.6, 0.4]]) assert.equal(Math.abs(X.loose(X.platform(5 * d, r, h))) < 1e-9, 5 * d === 90 || 5 * d === 270);
// numbered in opposite senses, the platform is loose in every position
for (const d of range(24)) {
  const { A, B } = X.platform(15 * d + 7);
  zero(X.loose({ A, B: [B[0], B[2], B[1]] }));
}
// at 90 degrees one motion is left, a real screw about the upright line
{
  const l = solve(X.rodsOf(X.platform(90)).map(([a, b]) => row(b, add(a, b, -1)))).left;
  assert.equal(l.length, 1);
  assert.equal(kind(l[0]), "screw");
  zero(size(cross(l[0].slice(0, 3), [0, 0, 1])) + size(X.axis(l[0])));
}
const lengths = (d) => X.rodsOf(X.platform(d)).map(([a, b]) => size(add(a, b, -1)).toFixed(6));
assert.equal(new Set(lengths(0)).size, 1);
for (const d of [5, 60, 90, 120]) assert.equal(new Set(lengths(d)).size, 2);

// all alike: rods that come from one by turning about an upright line
for (const n of [3, 6, 12]) {
  const a = vec(), d = vec(), spin = ([x, y, z], w) => [x * Math.cos(w) - y * Math.sin(w), x * Math.sin(w) + y * Math.cos(w), z];
  assert(solve(range(n).map((i) => row(spin(a, (2 * Math.PI * i) / n), spin(d, (2 * Math.PI * i) / n)))).rank < 6);
}

// the middle of two positions: the differences are velocities
{
  const w = 0.7, R = ([x, y, z]) => [x * Math.cos(w) - y * Math.sin(w), x * Math.sin(w) + y * Math.cos(w), z], g = (p) => add(R(p), [0.3, -0.2, 0.5]);
  const [p, q] = [vec(), vec()], mid = (x) => times(0.5, add(x, g(x))), u = (x) => add(g(x), x, -1);
  zero(dot(add(u(p), u(q), -1), add(mid(p), mid(q), -1)));
}

// the plate: snapping, and what is left
const T = (d, r) => [r * Math.cos((d * Math.PI) / 180), r * Math.sin((d * Math.PI) / 180)];
const radial = [90, 210, 330].map((d) => X.lineOf(T(d, 5), T(d, 11)));
zero(Math.hypot(...X.plate(radial).centre));
assert.deepEqual(X.plate([[1, 0, 0], [1, 0, 2], [-1, 0, 5]]).shift, [1, 0]);
assert.deepEqual(X.plate([[1, 0, 0], [0, 1, 0], [Math.SQRT1_2, Math.SQRT1_2, 1]]), {});
// two lines that are nearly parallel: the third is drawn to their far common point, and a turn about it is left
{
  const mid = [240, 232], pins = [90, 210, 330].map((d) => [mid[0] + T(d, 58)[0], mid[1] - T(d, 58)[1]]), l = [[320, 296], [136, 179]].map((e, i) => X.lineOf(pins[i], e));
  const end = X.snap(pins[2], [348, 349], l), s = X.plate([...l, X.lineOf(pins[2], end)]);
  assert(s.centre && Math.hypot(...s.centre) > 1e6);
  [...l, X.lineOf(pins[2], end)].forEach(([a, b], i) => zero(dot([-b, a], X.about(s.centre, pins[i])) / Math.hypot(...s.centre), 1e-8));
  // one line twice and a parallel one: a shift is left
  assert(X.plate([[0, 1, 0], [0, 1, 0], [0, 1, 1]]).shift);
}
// one rod can be removed, but not any one
for (const s of [["000", "001", "010", "100", "110", "200"], ["000", "001", "100", "111", "201", "211"]]) {
  const rods = s.map((n) => edges.find((e) => [e.k, ...e.a.filter((_, i) => i !== e.k)].join("") === n).row);
  assert.equal(solve(rods).rank, 5);
  assert.equal(rods.filter((_, i) => solve(rods.filter((_, j) => j !== i)).rank === 5).length, 4);
}
// the platform after the quarter turn: the sum of the squares of the sides has no part of first order
for (const [r, h] of [[0.7, 1], [1.6, 0.4]]) {
  const { A, B } = X.platform(90, r, h), D = range(3).map((i) => {
    const [j, k] = range(3).filter((x) => x !== i), e = add(A[k], A[j], -1), v = vec();
    return add(v, e, -dot(v, e) / dot(e, e));
  });
  zero([[0, 1], [0, 2], [1, 2]].reduce((q, [i, j]) => q + dot(add(B[i], B[j], -1), add(D[i], D[j], -1)), 0));
}
for (const k of range(200)) {
  const pins = [90, 210, 330].map((d) => T(d, 60)), ends = pins.map((p, i) => add(p, T(17 * k + 97 * i, 80))), l = pins.map((p, i) => X.lineOf(p, ends[i]));
  const near = X.snap(pins[2], ends[2], l.slice(0, 2)), s = X.plate([l[0], l[1], X.lineOf(pins[2], near)]);
  assert.equal(near !== ends[2], !!(s.centre || s.shift));
}
// play: about the root, and in proportion
zero(X.playMiddle(0.01) - Math.sqrt(0.001), 1e-4);
zero(X.playRim(0.01) - 0.001, 1e-5);
zero(10 * X.playMiddle(0.01) - 0.316, 1e-3);
// the still point has no arrow, and arrows are perpendicular
for (const _ of range(9)) {
  const c = X.still((n) => Math.floor(Math.abs(any()) * 7) % n), x = [2, -1];
  zero(dot(X.about(c, x), add(x, c, -1)));
}
console.log("Hold still: all calculations agree");
