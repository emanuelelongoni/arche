// By numbers: what the pieces and the text say.
import assert from "node:assert/strict";
import * as X from "./math.js";
const near = (a, b, e = 1e-7) => assert(Math.abs(a - b) <= e * (1 + Math.abs(b)), `${a} is not ${b}`);
const at = (p, q, e = 1e-7) => p.forEach((x, i) => near(x, q[i], e));
const gcd = (a, b) => (b ? gcd(b, a % b) : a);
let seed = 7;
const rnd = (a = 0, b = 1) => a + ((b - a) * (seed = (seed * 48271) % 2147483647)) / 2147483647;

// Two flat mirrors: 2q raisins, p of them in the room, for the angle p/q · 180°.
for (let q = 2; q <= 30; q++) for (let p = 1; p < q; p++) if (gcd(p, q) === 1) {
  const a = (180 * p) / q, l = X.between(a, a * 0.3137, 200);
  assert.equal(l.length, 2 * q);
  assert.equal(X.inRoom(l, a).length, p);
  assert(X.over(a, a * 0.3137, 200));
}
assert.equal(X.between(72, 20, 9).length, 10);
assert(!X.over(180 / Math.sqrt(2), 20, 100));

// A mirror in a mirror is a mirror; points and their images; the formula for distances.
for (let i = 0; i < 300; i++) {
  const m = X.circle(rnd(-2, 2), rnd(-2, 2), rnd(0.3, 2)), k = X.circle(rnd(-2, 2), rnd(-2, 2), rnd(0.3, 2)), z = [rnd(-3, 3), rnd(-3, 3)], y = [rnd(-3, 3), rnd(-3, 3)];
  if (Math.abs(X.far(m.c, k.c) - k.r) < 0.1 || [z, y].some((p) => X.far(p, m.c) < 0.1)) continue;
  const c = X.reflectCircle(m, k);
  if (X.far(z, c.c) < 0.1) continue;
  at(X.reflect(c, z), X.reflect(m, X.reflect(k, X.reflect(m, z))), 1e-5);
  at(X.reflect(m, X.reflect(m, z)), z);
  near(X.far(X.reflect(m, z), X.reflect(m, y)), (m.r ** 2 * X.far(z, y)) / (X.far(z, m.c) * X.far(y, m.c)), 1e-6);
}

// Two round mirrors: the crowd, and the speed.
for (const d of [2.05, 2.5, 3, 4]) {
  const m = X.twoMirrors(d), [a, b] = X.crowd(d), z = [d / 2, 1.5];
  m.forEach((k) => at(X.reflect(k, a), b));
  const l = X.chain(m, z, 9, 0), r = X.chain(m, z, 9, 1);
  assert(X.far(l.at(-1), a) < 0.2 && X.far(r.at(-1), b) < 0.2);
}
{
  const e = X.chain(X.twoMirrors(3), [1.5, 1], 7, 0).map((p) => X.far(p, X.crowd(3)[0])), phi = (1 + Math.sqrt(5)) / 2;
  near(e[4] / e[6], phi ** 8, 1e-2);
  near(X.crowd(3)[0][0], phi ** -2);
  assert(Math.abs(phi ** 8 - 46.98) < 0.005);
  const t = X.chain(X.twoMirrors(2), [1, 1], 40, 0).map((p) => X.far(p, [1, 0]));
  near(t[39] * 40, 1, 0.05);
  // the unit circle and the line Re x = 5/4: four times closer, crowding at 1/2 and 2
  const M = [X.circle(0, 0, 1), X.wall([1, 0], 1.25)], c = X.chain(M, [1.1, 0.4], 14, 0).map((p) => X.far(p, [0.5, 0]));
  near(c[11] / c[13], 4, 1e-3);
  // the unit circle and the line Re x = 1: the shift of w = 1/(x − 1) by 1
  const T = [X.circle(0, 0, 1), X.wall([1, 0], 1)], x = [0.2, 1.1], y = X.reflect(T[0], X.reflect(T[1], x)), w = ([a, b]) => { const u = a - 1, n = u * u + b * b; return [u / n, -b / n]; };
  near(Math.abs(w(y)[0] - w(x)[0]), 1);
  near(w(y)[1], w(x)[1]);
}

// The centre goes to ∞ and back, and nothing is lost on the way.
{
  const d = 1.19, l = X.chain(X.twoMirrors(d), [d / (d * d - 1), 0], 12, 0);
  l.forEach((p) => assert(X.finite(p) || p === X.INFINITY));
  assert(l.some(X.finite) && l.slice(3).some(X.finite));
  const m = X.circle(1, 2, 3);
  assert.equal(X.reflect(m, [1, 2]), X.INFINITY);
  at(X.reflect(m, X.INFINITY), [1, 2]);
  assert.equal(X.reflect(X.wall([1, 0], 1), X.INFINITY), X.INFINITY);
}

// Charges.
at(X.charges(3, 5).map(([, q]) => 1 / q), [1, -3, 8, -21, 55, -144]);
at(X.charges(2, 5).map(([, q]) => 1 / q), [1, -2, 3, -4, 5, -6]);
at(X.charges(2, 5).map(([x]) => x), [0, 1 / 2, 2 / 3, 3 / 4, 4 / 5, 5 / 6]);
near(X.total(X.charges(2, 200000)), Math.LN2, 1e-5);
for (const D of [2.2, 2.7, 3, 4.5]) {
  const l = X.charges(D, 200), s = l.map(([, q]) => 1 / Math.abs(q));
  for (let k = 1; k < 30; k++) near(s[k + 1], D * s[k] - s[k - 1]);
  for (let i = 0; i < 20; i++) { const w = rnd(0, 6.283), u = [Math.cos(w), Math.sin(w)]; near(X.potential(D, l, u), 1); near(X.potential(D, l, [D - u[0], u[1]]), 1); }
}
assert(Math.abs(X.total(X.charges(3, 10)) - X.limit(3)) < 1e-4);
assert.equal(X.limit(2), Math.LN2);
assert.throws(() => X.limit(Math.SQRT2), RangeError);
for (const D of [2.1, 3, 5]) { // the powers in the charges
  const l = (D + Math.sqrt(D * D - 4)) / 2;
  X.charges(D, 12).forEach(([, q], k) => near((Math.abs(q) * (l ** (k + 1) - l ** (-k - 1))) / (l - 1 / l), 1));
}
assert(Math.abs(X.total(X.charges(2, 10)) - Math.LN2) > 0.04);
{ // crossing at right angles: three charges
  const D = Math.SQRT2, l = X.charges(D, 2);
  at(l[1], [1 / D, -1 / D]);
  at(l[2], [D, 1], 1e-6);
  const u = [Math.cos(2), Math.sin(2)];
  near(1 / X.far(u, [0, 0]) + 1 / X.far(u, [D, 0]) - 1 / D / X.far(u, [D / 2, 0]), 1);
  near(2 - 1 / D, 1.293, 1e-3);
}
for (const n of [2, 3, 4, 7]) { // crossing with the angle 180°/n outside: the chain ends in the other centre
  const t = Math.PI / (2 * n), D = 2 * Math.cos(t), l = X.charges(D, 2 * n - 2);
  l.forEach(([, q], k) => near(1 / Math.abs(q), Math.sin((k + 1) * t) / Math.sin(t)));
  at(l.at(-1), [D, 1], 1e-6);
  l.forEach(([x], k) => { near(x, Math.sin(k * t) / Math.sin((k + 1) * t)); assert(!k || x > l[k - 1][0]); });
  // one chain holds all charges; on the outer part of both spheres they give 1
  const V = (u) => l.reduce((s, [x, q], k) => s + q / X.far(u, [k % 2 ? D - x : x, 0]), 0);
  for (const w of [2, 3, 4]) { near(V([Math.cos(w), Math.sin(w)]), 1); near(V([D - Math.cos(w), Math.sin(w)]), 1); }
}
near(X.charges(6 / 5, 2)[2][0], 30 / 11);
{ const S = X.total(X.charges(2, 10)); assert(S > 0.7365 && S < 0.737 && S - 1 / 12 > 0.653 && S - 1 / 12 < 0.7); }

// Three touching mirrors: ways home, heights, whole coefficients.
const STEP = [[[-1, 0], [0, 1]], [[-1, 2], [0, 1]], [[1, 0], [2, -1]]], mul = (A, B) => A.map((r) => [0, 1].map((j) => r[0] * B[0][j] + r[1] * B[1][j]));
for (let i = 0; i < 400; i++) {
  const z = [rnd(-1, 2), 10 ** rnd(-2.5, 0)], way = X.wayHome(z);
  let w = z, A = [[1, 0], [0, 1]], conj = false;
  for (const k of way) {
    const up = w[1];
    (w = X.reflect(X.THREE[k], w)), (A = mul(STEP[k], A)), (conj = !conj);
    if (k === 2) assert(w[1] > up);
    else near(w[1], up);
  }
  assert.equal(X.behind(w), -1);
  assert(way.every((k, j) => k !== way[j + 1]));
  assert.equal(Math.abs(A[0][0] * A[1][1] - A[0][1] * A[1][0]), 1);
  const x = z, c = A[1][0], d = A[1][1];
  near(w[1], z[1] / ((c * x[0] + d) ** 2 + (c * x[1]) ** 2), 1e-5);
}

assert.equal(X.rise(2, [0.5, 0.49999]), 1);
assert.equal(X.rise(2, [0.5, 0.5]), 0);
assert.equal(X.rise(2, [0.5, 0.50001]), -1);
assert.equal(X.rise(0, [0.3, 0.2]), 0);

{ // there and back: the same mirrors in the other order lead to the very first point
  const first = [0.311, 0.013];
  let way = [{ z: first }];
  for (let i = 0; i < 14; i++) for (const k of [1, 0, 2]) (assert(X.behind(way.at(-1).z) >= 0), (way = X.go(way, k)));
  assert.equal(way.length, 43);
  for (let i = 0; i < 14; i++) for (const k of [2, 0, 1]) way = X.go(way, k);
  assert.deepEqual(way, [{ z: first }]);
}

// Addresses.
// Fractions: the last digit is at least 2, and the last run is one letter shorter.
assert.deepEqual(X.euclid(13, 31), [2, 2, 1, 1, 2]);
for (let q = 2; q < 60; q++) for (let p = 1; p < q; p++) {
  if (X.euclid(p, q).reduceRight((x, a) => [x[1], a * x[1] + x[0]], [0, 1])[1] !== q) continue; // not in lowest terms
  const a = X.euclid(p, q), { word, at: i } = X.address(p / q, 200);
  assert(a.at(-1) >= 2);
  assert.deepEqual(X.corner(i), [p, q]);
  const rule = a.map((n, k) => (k % 2 ? "R" : "L").repeat(n - (k ? 0 : 1))).join("");
  assert.equal(word, rule.slice(0, -1));
}
// 7/5 lies in strip 1: its address is the one of 3/5, and the exchange of L and R gives the one of 2/5.
assert.equal(X.address(3 / 5, 9).word, "RL");
assert.equal(X.address(2 / 5, 9).word, "LR");
assert.equal(X.address(5 / 6, 9).word, "RRRR");
assert.equal(X.address(1 / 6, 9).word, "LLLL");
assert.deepEqual(X.walls(1), [[0, 1, 1, 1]]);
for (const [p, q, r, s] of X.walls(0.0005)) {
  assert.equal(q * r - p * s, 1);
  // the room above and the room below are images in the wall: the corner of the upper one goes to the mediant
  const m = X.circle((p / q + r / s) / 2, 0, (r / s - p / q) / 2);
  if (q !== s) near(X.reflect(m, [(p - r) / (q - s), 0])[0], (p + r) / (q + s), 1e-6);
}
for (let i = 0; i < 300; i++) {
  const x = rnd(0.02, 0.98), a = X.digits(x, 4), runs = X.runs(X.address(x, 4000).word), want = [["L", a[0] - 1], ["R", a[1]], ["L", a[2]]].filter(([, n]) => n);
  assert.deepEqual(runs.slice(0, want.length), want);
}
assert(X.sayWord(X.address(Math.PI - 3, 318).word).startsWith("6 × L, 15 × R, L, 292 × R"));
assert.deepEqual(X.digits(Math.PI - 3, 5), [7, 15, 1, 292, 1]);
assert(X.address(2 - Math.SQRT2, 12).word.startsWith("RLLRR") && X.address(Math.SQRT2 - 1, 12).word.startsWith("LRRLL"));
assert.equal(X.address((3 - Math.sqrt(5)) / 2, 12).word, "LRLRLRLRLRLR");
assert.equal(X.address((Math.sqrt(5) - 1) / 2, 12).word, "RLRLRLRLRLRL");
assert(Math.abs(Math.PI - 355 / 113) < 1 / (292 * 113 ** 2) && 1 / (292 * 113 ** 2) < 3e-7);
for (let q = 1; q <= 7; q++) for (let p = 1; p < q; p++) if (gcd(p, q) === 1) assert.equal(p / q > 0.7 && p / q < 0.72, p === 5 && q === 7);

// Dust.
for (const d of [2.05, 2.5, 3, 4]) for (let n = 1; n <= 8; n++) {
  const l = X.discs(d, n), k = 1 / (d - 1) ** 2;
  assert.equal(l.length, 3 * 2 ** (n - 1));
  assert(l.every((x) => 2 * x.r <= 2 * k ** (n - 1) * (1 + 1e-9)));
  // all discs meet the circle on which the dust lies
  l.forEach((x) => { const R = Math.sqrt((d * d) / 3 - 1); assert(Math.abs(X.len(x.c) - R) < x.r); });
}
for (let i = 1; i < 60; i++) { const e = 1.99 * 0.8 ** i; let n = 1; while (2 * 4 ** -(n - 1) > e) n++; assert(3 * 2 ** (n - 1) <= 12 / Math.sqrt(e)); }
assert(3 * Math.sqrt(8) * 100 < 1200);

// The die: the same place set by reading backwards, and the probability 2/3.
{
  const m = X.trio(2.4), z = [0.05, 0.02], t = [0, 1, 1, 2, 0, 2, 2, 1];
  at(X.back(m, t, z), X.front(m, [...t].reverse(), z));
  // there and back again: nothing is left of the word, and both raisins are at the start
  const there = X.range(15).flatMap(() => [0, 1]), home = [...there, ...[...there].reverse()];
  assert.deepEqual(X.reduce(home), []);
  at(X.front(m, home, z), z);
  at(X.back(m, home, z), z);
  let hits = 0, far = 0;
  const N = 40000;
  for (let i = 0; i < N; i++) { const l = X.range(120).map(() => Math.floor(rnd(0, 3))), w = X.reduce(l); hits += w[0] === l[0]; far += w.length / 120; }
  near(hits / N, 2 / 3, 0.01);
  near(far / N, 1 / 3, 0.02);
}

// Coins that touch: the numbers of the text.
{
  const count = (T) => { let c = 3; const st = [[[-1, 2, 2, 3], -1]]; while (st.length) { const [q, last] = st.pop(), s = q[0] + q[1] + q[2] + q[3]; for (let i = 0; i < 4; i++) { const k = 2 * (s - q[i]) - q[i]; if (i !== last && k >= q[i] && k <= T) { const r = [...q]; r[i] = k; c++; st.push([r, i]); } } } return c; };
  const n = [1000, 10000, 100000].map(count);
  assert.deepEqual(n, [3328, 67166, 1359170]);
  near(n[1] / n[0], 20.18, 1e-3); near(n[2] / n[1], 20.24, 1e-3); near(10 ** 1.3057, 20.2, 2e-3);
}

// The coins of the piece: whole curvatures, the same ones as by exchange, no overlap, and less and less free.
{
  X.MIRRORS.forEach((m, k) => X.COINS.forEach((c, i) => { if (i !== k) { const d = m.n ? Math.abs(c.c[0] * m.n[0] + c.c[1] * m.n[1] - m.h) : Math.abs(X.far(m.c, c.c) ** 2 - m.r ** 2 - c.r ** 2); near(d, 0); } }));
  const l = X.coins(5), all = l.flat();
  assert.deepEqual(l.map((x) => x.length), [3, 4, 12, 36, 108, 324]);
  all.forEach((c, i) => { near(1 / c.r, Math.round(1 / c.r), 1e-6); for (let j = 0; j < i; j++) assert(X.far(c.c, all[j].c) > (c.r + all[j].r) * (1 - 1e-6)); assert(X.len(c.c) + c.r < 1 + 1e-6); });
  assert.deepEqual(l[1].map((c) => Math.round(1 / c.r)).sort((a, b) => a - b), [3, 6, 6, 15]);
  assert(l.every((_, j) => !j || X.left(l.slice(0, j + 1)) < X.left(l.slice(0, j))));
}

// Zaremba: for each denominator from 2 to 5000 a fraction between 0 and 1 in lowest terms with all digits at most 5.
for (let q = 2; q <= 5000; q++) {
  let ok = false;
  for (let p = 1; p < q && !ok; p++) if (gcd(p, q) === 1) { let a = q, b = p; ok = true; while (b) { if (Math.floor(a / b) > 5) { ok = false; break; } [a, b] = [b, a % b]; } }
  assert(ok, q);
}

// The small room: six motions, the angle at ϱ.
{
  const rho = [0.5, Math.sqrt(3) / 2], ax = [X.wall([1, 0], 0.5), X.circle(0, 0, 1), X.circle(1, 0, 1)];
  ax.forEach((m) => at(X.reflect(m, rho), rho));
  at(X.reflect(ax[1], [1, 0]), [1, 0]);
  at(X.reflect(ax[2], [2, 0]), [2, 0]);
  const small = [0.2, 1.4], six = [small];
  for (const p of six) for (const m of ax.slice(0, 2)) { const q = X.reflect(m, p); if (!six.some((s) => X.far(s, q) < 1e-9)) six.push(q); }
  assert.equal(six.length, 6);
  six.forEach((p) => assert.equal(X.behind(p), -1));
}

// The sentences of the pieces.
assert.match(X.sayWedge(100, 30, 1), /are 3 raisins/);
assert.match(X.sayTwo(2, [1, 1], 0), /touch/);
assert.match(X.sayTwo(2.04, [1.2, 1.1], 40), /is less than 0\.0000001 away/);
assert.match(X.sayTwo(2.13, [1.0662033496096854, 0.3663653495064758], 23), /is less than 0\.0000001 away/);
for (const x of [0, 4.9e-8, 5e-8, 5.0001e-8, 9.99e-8]) assert.equal(X.small(x), "less than 0.0000001");
assert.equal(X.small(1e-7), "0.0000001");
{ // six steps to a very small height, which is not 0
  let z = [0.311, 0.013];
  for (const k of [1, 0, 2, 1, 0, 2]) z = X.reflect(X.THREE[k], z);
  assert(z[1] > 3.79e-5 && z[1] < 3.8e-5);
  assert.match(X.sayRoom(z, 6, ""), /its height is greater than 0 and less than 0\.0001\./);
  assert.equal(X.sayHeight(1e-4), "0.0001");
}
assert.match(X.sayTwo(1.5, [1, 1.3], 5), /82\.8°/);
assert.match(X.sayDust(3, 1), /There are 3 discs/);
console.log("circles: all numbers agree");
