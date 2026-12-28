// By numbers: what the pieces and the text say.
import assert from "node:assert/strict";
import * as X from "./math.js";
const close = (a, b, e = 1e-9) => assert(Math.abs(a - b) < e, `${a} is not ${b}`);
let seed = 5;
const rnd = () => (seed = (seed * 48271) % 2147483647) / 2147483647, int = (n) => Math.floor(rnd() * n);
const range = (n, from = 0) => Array.from({ length: n }, (_, i) => i + from);
const binom = (n, k) => (k < 0 || k > n ? 0 : k ? (binom(n - 1, k - 1) * n) / k : 1);

// pins: threads are the formula, the band holds the curve, the halves have the pins that are there already
for (let i = 0; i < 200; i++) {
  const P = range(4).map(() => [rnd() * 10 - 5, rnd() * 10 - 5]), t = rnd(), s = 1 - t;
  const q = [0, 1].map((k) => s ** 3 * P[0][k] + 3 * s * s * t * P[1][k] + 3 * s * t * t * P[2][k] + t ** 3 * P[3][k]);
  X.at(P, t).forEach((x, k) => close(x, q[k]));
  const abcd = X.powers(P.map((p) => p[0]));
  close(abcd.reduce((r, c, k) => r + c * t ** k, 0), q[0]);
  X.pinsOf(abcd).forEach((x, k) => close(x, P[k][0]));
  X.at(X.half(P), t).forEach((x, k) => close(x, X.at(P, t / 2)[k]));
}
X.pinsOf([0, 1, 0, 0]).forEach((x, k) => close(x, k / 3));
X.pinsOf([0, 0, 1, 0]).forEach((x, k) => close(x, [0, 0, 1 / 3, 1][k]));

// the triangle
assert.deepEqual(X.triangle(X.edges.regions, 7)[0], [1, 2, 4, 8, 16, 31, 57]);
assert.deepEqual(X.triangle(X.edges.doubling, 7)[0], range(7).map((n) => 2 ** n));
assert.deepEqual(X.triangle(X.edges.squares, 7)[0], range(7).map((n) => n * n));
assert.deepEqual(X.triangle(X.edges.cubes, 7)[0], range(7).map((n) => n ** 3));
for (let n = 1; n < 12; n++) assert.equal(1 + binom(n, 2) + binom(n, 4), range(5).reduce((s, k) => s + binom(n - 1, k), 0));
{
  // 1 + (x over 2) + (x over 4) in powers
  const p = (x) => x ** 4 / 24 - x ** 3 / 4 + (23 * x * x) / 24 - (3 * x) / 4 + 1;
  for (let x = -8; x < 12; x++) close(p(x), 1 + (x * (x - 1)) / 2 + (x * (x - 1) * (x - 2) * (x - 3)) / 24, 1e-7);
  for (let i = 0; i < 60; i++) {
    const edge = range(7).map(() => int(19) - 9), c = X.inPowers(edge), rows = X.triangle(edge, 7);
    rows[0].forEach((a, x) => close(c.reduce((r, [u, v], k) => r + (u / v) * x ** k, 0), a, 1e-6));
    rows.slice(1).forEach((r, k) => r.forEach((d, j) => assert.equal(d, rows[k][j + 1] - rows[k][j])));
  }
}
// the regions, counted: Euler's rule for the drawing with points in general position on a circle
for (let n = 1; n < 9; n++) {
  const a = range(n).map((i) => (2 * Math.PI * (i + 0.37 * rnd())) / n), between = (x, u, v) => x > u && x < v;
  let lines = 0, cross = 0;
  const L = range(n).flatMap((i) => range(n - i - 1, i + 1).map((j) => [i, j]));
  L.forEach(([i, j], k) => (lines++, L.slice(k + 1).forEach(([p, q]) => { if (new Set([i, j, p, q]).size === 4 && between(a[p], a[i], a[j]) !== between(a[q], a[i], a[j])) cross++; })));
  assert.equal(1 + lines + cross, 1 + binom(n, 2) + binom(n, 4));
}

// the ramp: the goal can be reached with the buttons without leaving the picture, and not at the start
{
  assert(!X.reached([3, -1]));
  const fits = (m) => Math.abs(X.value(m)) <= 3.1 && Math.abs(m[0]) <= 12, seen = new Map([["3,-1", 0]]), todo = [[3, -1]];
  let found = null;
  while (todo.length && !found) {
    const m = todo.shift();
    for (const [a, b] of [[1, 0], [-1, 0], [0, 1], [0, -1]]) {
      const q = [m[0] + a, m[1] + b];
      if (!fits(q) || seen.has(`${q}`)) continue;
      seen.set(`${q}`, seen.get(`${m}`) + 1), todo.push(q);
      if (X.reached(q)) found ??= [q, seen.get(`${q}`)];
    }
  }
  assert(found && found[1] > 3);
  close(X.value([7, -5]), 7 - 5 * Math.SQRT2);
}
// three waves for the parabola: every product misses a letter
for (let i = 0; i < 50; i++) { const [A, B, C] = [rnd(), rnd(), rnd()]; close((A + B + C) ** 2, A * A + 2 * A * B + B * B + (C * C + 2 * A * C) + 2 * B * C); }
// n differences of x^n
for (let n = 1; n < 7; n++) {
  const s = range(n).map(() => 1 + int(5)), x = int(5);
  let d = 0;
  for (let m = 0; m < 1 << n; m++) { const on = range(n).filter((i) => (m >> i) & 1); d += (-1) ** (n - on.length) * (x + on.reduce((r, i) => r + s[i], 0)) ** n; }
  assert.equal(d, s.reduce((r, v) => r * v, 1) * range(n, 1).reduce((r, v) => r * v, 1));
}

// squares: 7/5 comes to an end with 1 + 2 + 2 squares, the root does not, and the mad area is always -1
{
  let s = X.start(), n = 0;
  const w = X.widths.fraction.w;
  for (let r; (r = X.cut(s, w)); s = r) n++;
  assert.equal(n, 5);
  close(s.squares.reduce((a, q) => a + X.length(q.side, w) ** 2, 0), w);
  s = X.start();
  for (let i = 0; i < 12; i++) {
    s = X.cut(s, Math.SQRT2);
    assert.equal(s.squares.reduce((a, q) => a + X.mad(q.side, -1) ** 2, 0) + X.mad(s.x, -1) * X.mad(s.y, -1), -1);
    const a = X.length(s.x, Math.SQRT2), b = X.length(s.y, Math.SQRT2);
    if (i % 2 === 0) close(Math.max(a, b) / Math.min(a, b), 1 + Math.SQRT2, 1e-6);
  }
}

// the grid
assert.equal(X.det(...X.LONG), -1);
assert.deepEqual([3 * 3 - 2 * 4, 3 * 2 - 2 * 3, 3 * 4 - 4 * 3, 3 * 3 - 4 * 2], [1, 0, 0, 1]);
{
  let worse = 0;
  for (let i = 0; i < 3000; i++) {
    const p = [rnd() * 600 - 300, rnd() * 400 - 200], best = X.far(X.nearest(p), p);
    close(X.far(X.rounded([[1, 0], [0, 1]], p), p), best, 1e-6);
    if (X.far(X.rounded(X.LONG, p), p) > best + 1e-6) worse++;
  }
  assert(worse > 1500 && worse < 3000, `${worse}`);
  // from the long pair to a shortest one in four presses, not fewer
  let level = [X.LONG], steps = 0;
  const short = ([a, b]) => Math.hypot(...a) === 1 && Math.hypot(...b) === 1;
  while (!level.some(short)) level = level.flatMap(([a, b]) => [1, -1].flatMap((s) => [[[a[0] + s * b[0], a[1] + s * b[1]], b], [a, [b[0] + s * a[0], b[1] + s * a[1]]]])), steps++;
  assert.equal(steps, 4);
}
// shortening finds a shortest arrow
for (let i = 0; i < 300; i++) {
  let v = [int(41) - 20, int(41) - 20], w = [int(41) - 20, int(41) - 20];
  if (!X.det(v, w)) continue;
  const V = v, W = w, sq = (p) => p[0] ** 2 + p[1] ** 2;
  for (;;) {
    if (sq(v) > sq(w)) [v, w] = [w, v];
    const m = Math.round((v[0] * w[0] + v[1] * w[1]) / sq(v)), u = [w[0] - m * v[0], w[1] - m * v[1]];
    if (sq(u) >= sq(w)) break;
    w = u;
  }
  if (sq(v) > sq(w)) [v, w] = [w, v];
  let least = Infinity;
  for (let a = -60; a <= 60; a++) for (let b = -60; b <= 60; b++) if (a || b) least = Math.min(least, sq([a * V[0] + b * W[0], a * V[1] + b * W[1]]));
  assert(sq(v) <= least);
  assert((Math.PI * sq(v)) / 4 / Math.abs(X.det(v, w)) <= Math.PI / 2 / Math.sqrt(3) + 1e-9);
}
close(Math.PI / 2 / Math.sqrt(3), 0.9069, 1e-4);

// hands: two tasks keep the sign of the area, one does not
assert.deepEqual(Object.values(X.hands).map((h) => Math.sign(X.area(...h.goal))), [1, 1, -1]);
for (const h of Object.values(X.hands)) assert(!X.near([1, 0], [0, 1], h.goal));

// stays: three of the measured things never change
for (let i = 0; i < 300; i++) {
  const v = [rnd() * 3 - 1.5, rnd() * 3 - 1.5], w = [rnd() * 3 - 1.5, rnd() * 3 - 1.5];
  if (Math.abs(X.area(v, w)) < 0.05) continue;
  const m = X.measures(v, w);
  close(m.middle, 1), close(m.parallel, 0.5), close(m.areas, 0.5);
}
close(X.measures([1, 0], [0, 1]).angle, 90);

// your turn
for (let n = 1; n < 7; n++) for (let T = 0; T < 1 << n; T++) {
  let sum = 0;
  for (let S = T; S; S = (S - 1) & T) sum += (-2) ** (S.toString(2).replaceAll("0", "").length - 1);
  assert.equal(sum, T.toString(2).replaceAll("0", "").length % 2);
}
for (let d = 0; d < 8; d++) {
  const next = range(d + 1).reduce((s, k) => s + (-1) ** (d - k) * binom(d + 1, k) * 3 ** k, 0);
  assert.equal(next, 3 ** (d + 1) - 2 ** (d + 1));
}
console.log("basis: all numbers agree");
