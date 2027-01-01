// By numbers: what the pieces and the text say.
import assert from "node:assert/strict";
import * as X from "./math.js";
const near = (a, b, e = 1e-6) => assert(Math.abs(a - b) <= e * (1 + Math.abs(b)), `${a} is not ${b}`);
const { TAU, area, length, polar, step } = X, PI = Math.PI;
const flow = (z, t, n) => { for (let k = 0; k < n; k++) z = step(z, t / n); return z; };
const integral = (f, a, b, n = 20000) => { let s = 0; for (let k = 0; k < n; k++) s += f(a + ((k + 0.5) * (b - a)) / n); return (s * (b - a)) / n; };
let seed = 5;
const rnd = () => (seed = (seed * 48271) % 2147483647) / 2147483647;

// Two islands.
near(area(X.STAR), PI);
assert(length(X.STAR) > 2 * TAU);
near(Math.max(...flow(polar(() => 1), 0.3, 600).map((p) => X.far(p, [0, 0]))), Math.sqrt(0.4), 2e-3);
for (const z of [X.star(1000), X.lake(800), X.handed([1, 1.4, 0.6, 1.5, 0.8, 1.2, 1, 0.5, 1.6, 0.9], 1200)]) {
  const w = flow(z, 0.02, 400);
  near((area(z) - area(w)) / 0.02, TAU, 0.03);
  // the square of the length falls at least as fast as 8π² for each unit of time
  assert(length(z) ** 2 - length(w) ** 2 > 8 * PI * PI * 0.02 * 0.98);
}
const L = X.life(X.STAR);
L.forEach((z, k) => k && assert(length(z) ** 2 - 4 * PI * area(z) < length(L[k - 1]) ** 2 - 4 * PI * area(L[k - 1]) + 0.02));
{ const z = L.at(-1), c = [0, 1].map((i) => z.reduce((s, p) => s + p[i], 0) / z.length), r = z.map((p) => X.far(p, c)); assert(Math.max(...r) / Math.min(...r) < 1.02); }
L.forEach((z, k) => near(area(z), PI * (1 - (0.985 * k) / 60), 0.01));

near(X.STAR_LENGTH, 13.58537616, 1e-8);
assert(length(X.STAR) < X.STAR_LENGTH && X.STAR_LENGTH - length(X.STAR) < 0.02);
for (const s of X.speeds(() => [1, 0, 0], 12)) { near(s.bend, 1); near(X.far(s.p, s.to), 0.07); near(X.far(s.to, [0, 0]), 0.93); }
{ // the star: derivatives, direction and curvature against small differences on the smooth coast
  const at = (t) => { const r = X.starRadius(t)[0]; return [r * Math.cos(t), r * Math.sin(t)]; }, l = X.speeds(X.starRadius, 20), h = 1e-4;
  assert.equal(l.length, 20);
  for (const { p, bend, N } of l) {
    const t = Math.atan2(p[1], p[0]), [a, b, c] = [at(t - h), at(t), at(t + h)], d = [(c[0] - a[0]) / (2 * h), (c[1] - a[1]) / (2 * h)], e = [(a[0] - 2 * b[0] + c[0]) / (h * h), (a[1] - 2 * b[1] + c[1]) / (h * h)], v = Math.hypot(...d);
    near(X.far(b, p), 0, 1e-9); near((d[0] * N[0] + d[1] * N[1]) / v, 0, 1e-5); near(Math.hypot(...N), 1); near(d[0] * N[1] - d[1] * N[0], v, 1e-5);
    near((d[0] * e[1] - d[1] * e[0]) / v ** 3, bend, 1e-4);
  }
  near(l[0].p[0] ** 2 + l[0].p[1] ** 2, X.starRadius(-PI / 10)[0] ** 2, 1e-4);
}

// Two coasts keep their distance.
{
  let y = X.LAKE, z = X.SMALL.map(([a, b]) => [a + 0.55, b + 0.2]), d = X.nearest(y, z)[0];
  assert(!X.crossing(y, z));
  for (let k = 0; k < 40; k++) { (y = flow(y, 0.004, 4)), (z = flow(z, 0.004, 4)); const e = X.nearest(y, z)[0]; assert(e > d - 2e-3); d = e; }
}

// The reaper: κ = cos θ with θ = x; the speed for the width w.
for (const x of [-1.2, 0, 0.7]) { const f = (u) => -Math.log(Math.cos(u)), h = 1e-4, f1 = (f(x + h) - f(x - h)) / (2 * h), f2 = (f(x + h) - 2 * f(x) + f(x - h)) / (h * h); near(f2 / (1 + f1 * f1), 1, 1e-5); }
// The paperclip: outward speed −F_t/|∇F| against the curvature, and its area.
for (const T of [0.2, 1, 3, 20]) {
  if (T < 5) for (const [x, y] of X.paperclip(T).filter((_, i) => i % 17 === 3)) {
    const e = Math.exp(T), Fx = e * Math.sin(x), Fy = Math.sinh(y), g = Math.hypot(Fx, Fy), Fxx = e * Math.cos(x), Fyy = Math.cosh(y);
    near((e * Math.cos(x)) / g, (Fxx * Fy * Fy + Fyy * Fx * Fx) / g ** 3, 1e-5);
  }
  const a = Math.acos(Math.exp(-T));
  near(integral((x) => Math.acosh(Math.max(1, Math.exp(T) * Math.cos(x))), -a, a), PI * T, 1e-4);
}
assert(Math.abs(2 * Math.acosh(Math.exp(20)) - 41.4) < 0.05);
near(integral((x) => -Math.log(Math.cos(x)), -PI / 2, PI / 2, 200000), PI * Math.LN2, 1e-4);
near(area(X.paperclip(1, 2000)), TAU, 1e-3);
near(area(flow(X.even(X.paperclip(1), 300), 0.5, 400)), PI, 0.01);

// Small waves: the motion of a circle with waves, against ε = c R^(n² − 1).
for (const n of [2, 3, 5]) {
  const e = 0.004, z = flow(polar((t) => 1 + e * Math.cos(n * t), 480), 0.095, 1500), r = z.map((p) => X.far(p, [0, 0])), R = Math.sqrt(0.81);
  near((Math.max(...r) - Math.min(...r)) / 2 / R / e, R ** (n * n - 2), 0.05);
}
assert(Math.abs(0.9 ** -23 - 11.3) < 0.1);
assert(Math.abs(2 ** 99 / 6.3e29 - 1) < 0.01 && Math.abs(2 ** 99 * 1e-25 - 63000) < 500);

// Rings: the mean number of meetings, never zero between the two radii, Bonnesen and Gage.
for (const [name, z] of X.SHAPES) {
  const [a, b] = X.DISCS[name], { A, L: l } = X.COASTS[name];
  near(area(z), A, 2e-3); near(length(z), l, 1e-3);
  for (const r of [a, (a + b) / 2, b]) assert(r * l >= A + PI * r * r - 1e-9);
  for (const r of [0.3, (a + b) / 2 + 0.01, 2]) {
    let sum = 0, none = 0;
    for (let k = 0; k < 4000; k++) { const h = X.hits(name, X.thrown(name, r, rnd), r); (sum += h), (none += h === 0); assert(h % 2 === 0); }
    near(sum / 4000, X.meanHits(name, r), 0.05);
    if (r > a && r < b) assert.equal(none, 0);
  }
}
for (const [p, q] of [[1, 1], [2, 1], [5, 1]]) {
  const v = (t) => Math.hypot(p * Math.sin(t), q * Math.cos(t)), k2 = integral((t) => (p * q) ** 2 / v(t) ** 5, 0, TAU), l = integral(v, 0, TAU), A = PI * p * q;
  assert(k2 >= (PI * l) / A - 1e-9);
  assert((PI * l) / A >= (4 * PI * PI) / l - 1e-9);
  near(integral((t) => ((p * q) / v(t)) * ((p * q) / v(t) ** 3) * v(t), 0, TAU), l);
}

// Cells: the inner angle is 120 degrees, and the area follows the law. The arcs are only scaled: single walls need not move at the speed of their bend.
for (let n = 2; n <= 10; n++) {
  const z = X.cellPath(n, 1, 400), k = 400, a = z[k], u = [z[k + 1][0] - a[0], z[k + 1][1] - a[1]], v = [z[k - 1][0] - a[0], z[k - 1][1] - a[1]];
  near(Math.acos((u[0] * v[0] + u[1] * v[1]) / Math.hypot(...u) / Math.hypot(...v)) / PI, 2 / 3, 1e-2);
  assert(area(z) > 0);
  // the area law while the cell exists
  const end = Math.min(1, X.cellEnd(n)), [t1, t2] = [0.3 * end, 0.8 * end];
  assert(X.cellArea(n, t1) > 0 && X.cellArea(n, t2) > 0);
  near(X.cellArea(n, t2) - X.cellArea(n, t1), ((n - 6) * PI * (t2 - t1)) / 3);
  if (n < 6) near(X.cellArea(n, X.cellEnd(n)), 0);
}
assert(Math.abs(X.cellEnd(2) - 0.24) < 0.005 && Math.abs(X.cellEnd(5) - 0.95) < 0.006 && Math.abs(1 / TAU - 0.16) < 0.005);

const words = [];
// Two discs with a tongue between them: the length of the shores, the area, and the inequality that fails.
for (const l of [2, 10, 48, 100, 1000]) {
  const { z, L, A, K } = X.tongue(l);
  near(length(z), L, 0.02);
  assert(A < 8 && K < 12 * PI && (l < 48 || (L > 2 * l && (PI * L) / A > K)));
  assert(area(z) > 0 && Math.abs(A - area(z)) < 0.01);
  words.push(X.sayTongue(l));
}
near(X.tongue(48).A, 7.32080873);
assert(/is 33\.5, .* is 46\.4\./.test(X.sayTongue(48)));
// Lines with a crossing: the difference of the loops stays, each loses between π and 2π.
{
  const l = X.crossedLife(X.EIGHT), of = (z) => X.loops(z).map((p) => Math.abs(area(p))), [a, b] = of(X.EIGHT);
  assert(l.length === 51);
  for (const [, z] of l) { const [c, d] = of(z); near(c - d, a - b, 0.005); }
  const [t, z] = l[25], loss = (b - of(z)[1]) / t;
  assert(loss > PI && loss < TAU);
  assert(l.at(-1)[0] < Math.min(a, b) / PI);
  const m = X.crossedLife(X.INNER), w = of(X.INNER);
  assert(m.at(-1)[0] < Math.min(...w) / PI);
  console.log("eight", a.toFixed(2), b.toFixed(2), "until", l.at(-1)[0].toFixed(3), "inner", w.map((x) => x.toFixed(2)), "until", m.at(-1)[0].toFixed(3));
}
// The problems: rectangle and disc; the time of the ball.
near(0.81 / 2, (0.81 * PI) / TAU);
assert(200 / TAU < 31.84 && 200 / TAU > 31.83);
near((50 ** 2 + 1 ** 2) / 2, 1250.5);
// The two nearest places of polygons, a ring that touches, the difference of the loops, and the limit in the paperclip.
near(X.nearest([[0, 0], [4, 0], [4, 1], [0, 1]], [[2, 1.5], [3, 3], [1, 3]])[0], 0.5);
assert.deepEqual(X.nearest([[2, 1.5], [3, 3], [1, 3]], [[0, 0], [4, 0], [4, 1], [0, 1]])[2], [2, 1]);
for (const [name, c, r, n] of [["track", [0, 0], 0.7, 2], ["track", [0, 0], 1.7, 2], ["track", [0, 0], 1, 4], ["track", [1, 0.7], 0.5, 2], ["track", [1, 0], 0.6, 0], ["track", [1, 0], 0.7, Infinity],
  ["disc", [1.2, 0], 0.2, 1], ["disc", [0.0001, 0], 1, 2], ["disc", [0, 0], 1, Infinity], ["disc", [0, 0], 0.9, 0],
  ["oval", [0, 0], 0.8, 2], ["oval", [0, 0], 1.7, 2], ["oval", [0, 0], 1.2, 4], ["oval", [0, 0], 0.5, 0], ["oval", [1.9, 0], 0.2, 1]]) assert.equal(X.hits(name, c, r), n, `${name} ${c} ${r}`);
for (let k = 0; k < 2000; k++) for (const [name, z] of X.SHAPES) { // the true coasts against a fine count of sign changes
  const r = 0.2 + 1.8 * rnd(), c = X.thrown(name, r, rnd), N = 720, f = X.range(N).map((i) => { const t = (TAU * (i + 0.37)) / N, q = name === "disc" ? [Math.cos(t), Math.sin(t)] : name === "oval" ? [1.7 * Math.cos(t), 0.8 * Math.sin(t)] : null; return q && X.far(q, c) - r; });
  if (name !== "track" && Math.min(...f.map(Math.abs)) < 1e-3 && X.hits(name, c, r) > 0) { const m = f.filter((v, i) => v * f[(i + 1) % N] < 0).length; assert(m <= X.hits(name, c, r)); }
}
{ const [a, b] = X.loops(X.EIGHT).map((p) => Math.abs(area(p))); near(Math.abs(a - b), 1.5 * 1.2435 * 0.32 * PI, 1e-3); }
for (const [t, z] of X.crossedLife(X.EIGHT)) assert(/It is about 1\.9\./.test(X.sayLoop("eight", [t, z])));
for (const T of [1, 5]) for (const x of [0, 1, 1.5, 1.57]) { const g = Math.acosh(Math.max(1, Math.exp(T) * Math.cos(x))) - T; assert(g <= Math.LN2 + 1e-12 && g >= Math.log(Math.cos(x)) - 1e-12); }

// Every sentence that a piece can say.
for (const f of [0, 0.3, 0.98]) words.push(X.sayIslands(f, X.STAR));
for (const t of [0, 0.2]) words.push(X.sayPull(X.STAR, t));
for (const r of [0.3, 1.2, 1.95]) { // a disc has the numbers of the circle
  const z = X.even(X.handed(X.range(10).map(() => r)));
  near(Math.max(...z.map((p) => Math.abs(X.far(p, [0, 0]) - r))), 0, 1e-3);
  words.push(X.sayPull(z, 0, r), X.sayPull(z, 0.02, r));
  assert(X.sayPull(z, 0, r).includes("is 0.00,"));
}
assert(X.sayPull(X.DISC, 0, 0.3).endsWith("0.045."));
{ // between two hands the radius stays between their values, and it leaves each hand without a bend
  const z = X.handed([1.95, 0.3, 0.3, 1.95, 1, 1, 1, 1, 1, 1], 10000).map((p) => X.far(p, [0, 0]));
  assert(Math.min(...z) >= 0.3 - 1e-12 && Math.max(...z) <= 1.95 + 1e-12);
  for (let i = 1; i < 9999; i++) assert(Math.abs(z[i + 1] - 2 * z[i] + z[i - 1]) < 1.65 * 6 * 1e-6);
}
for (const w of [0.4, 1, 3]) for (const t of [0, 0.7]) words.push(X.sayCape(w, t));
for (const n of [1, 2, 3, 5, 8]) for (const R of [1, 0.9, 0.5, 0.3]) words.push(X.sayRipples(n, R));
for (const [s] of X.SHAPES) for (const r of [0.2, 1, 2]) words.push(X.sayRings(s, r, []), X.sayRings(s, r, [0, 2, 4]), X.sayThrows([]), X.sayThrows([2, 1]));
words.push(X.sayHoney(0), X.sayHoney(1));
for (const T of [0.05, 1, 3.25]) words.push(X.sayClip(T));
for (let n = 2; n <= 10; n++) words.push(X.sayCell(n, 0), X.sayCell(n, Math.min(0.5, X.cellEnd(n))));
for (const s of words) assert(!/NaN|undefined|Infinity/.test(s), s);
console.log(words.filter((_, i) => i % 9 === 0).join("\n"));
