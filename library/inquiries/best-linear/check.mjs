// By numbers: what the pieces and the text say.
import assert from "node:assert/strict";
import * as X from "./math.js";
const near = (a, b, e = 1e-9) => assert(Math.abs(a - b) < e, `${a} is not ${b}`);
const rnd = (() => { let s = 12345; return (a = 0, b = 1) => ((s = (s * 48271) % 2147483647), a + ((b - a) * s) / 2147483647); })();
const dot = (a, b) => a[0] * b[0] + a[1] * b[1], fact = (n) => (n < 2 ? 1 : n * fact(n - 1));

// under the glass: the rest is at most half of the square of the step, and it disappears except on the crease
for (let i = 0; i < 300; i++) {
  const a = [rnd(-1.5, 1.5), rnd(-1.5, 1.5)], h = rnd(-1, 1), k = rnd(-1, 1), f = X.sheets.pulled.f, p = f(a), q = f([a[0] + h, a[1] + k]);
  assert(Math.hypot(q[0] - p[0] - h - 0.5 * k * Math.cos(2 * a[1]), q[1] - p[1] - k - 0.4 * a[0] * h) <= 0.5 * (h * h + k * k) + 1e-12);
  assert(X.rest(f, a, 0.01) < 0.006);
  assert(X.rest(X.sheets.twisted.f, a, 0.001) < 0.01);
  const c = X.back(f, p);
  assert(Math.hypot(f(c)[0] - p[0], f(c)[1] - p[1]) < 0.002);
}
{
  const d = X.besideCrease([0.6, 0.35]), a = [0.6 - d * Math.cos(0.5), 0.35 - d * Math.sin(0.5)];
  for (const r of [0.1, 0.001]) assert(X.rest(X.sheets.folded.f, a, r) > 0.5);
}
near(1.03 * 0.98, 1.0094);

// distances
for (let i = 0; i < 2000; i++) {
  const v = [rnd(-1, 1), rnd(-1, 1)], r = Math.hypot(...v), u = [v[0] / r, v[1] / r], h = [rnd(-2, 2), rnd(-2, 2)], rest = Math.hypot(v[0] + h[0], v[1] + h[1]) - r - dot(u, h);
  assert(rest > -1e-12);
  const s = (rnd() * r) / 2 / Math.hypot(...h), g = [h[0] * s, h[1] * s];
  assert(Math.hypot(v[0] + g[0], v[1] + g[1]) - r - dot(u, g) <= dot(g, g) / r + 1e-12);
}
for (const [name, { at }] of Object.entries(X.houses)) {
  const p = X.best(at), least = X.total(at, p), house = at.includes(p);
  for (let i = 0; i < 3000; i++) assert(X.total(at, [rnd(0, 700), rnd(0, 470)]) >= least - 1e-9);
  assert.equal(house, name === "flat");
  if (!house) near(Math.hypot(...X.units(at, p).reduce((a, b) => [a[0] + b[0], a[1] + b[1]])), 0, 1e-6);
}
{
  const p = X.best(X.houses.three.at), u = X.units(X.houses.three.at, p);
  near(dot(u[0], u[1]), -0.5, 1e-6), near(dot(u[1], u[2]), -0.5, 1e-6);
  const [a, b, c] = X.houses.flat.at, w = X.units([a, c], b);
  assert(dot(w[0], w[1]) < -0.5);
}

// the beach
{
  const c = X.fastest(), s = X.shares(c), t = X.time(c);
  s.forEach((v) => near(v, s[0], 1e-9));
  for (let i = 0; i < 2000; i++) assert(X.time([rnd(0, 50), rnd(0, 50), rnd(0, 50)]) >= t - 1e-12);
  assert(X.time([12.5, 25, 37.5]) - t > 1);
  const w = X.shares([10, 30, 20]);
  near((X.time([10.0001, 30, 20]) - X.time([9.9999, 30, 20])) / 0.0002, w[0] - w[1], 1e-6);
}

// the vase
near(X.radius(1), 1), near(X.radius(2.2), 0.44, 1e-12);
for (const a of [10, 40, 60, 63, 65, 80]) {
  const way = X.string(a), c = Math.cos((a * Math.PI) / 180);
  for (let i = 1; i < way.length; i += 50) { const m = X.measure(way, i); near(m.r * Math.cos(m.angle), c, 2e-4); assert(m.r > c - 1e-4); }
  assert.equal(way.some((p) => p[0] > 2.2), c < 0.44);
}

// the peel, counted with points
for (const { at } of Object.values(X.shapes)) {
  const t = 40, A = X.area(at), L = X.edge(at);
  near(X.turns(at).reduce((s, [a, b]) => s + b - a, 0), 2 * Math.PI, 1e-9);
  let n = 0;
  for (let x = -50; x < 320; x++) for (let y = -50; y < 260; y++) if (X.inside(at, [x + 0.5, y + 0.5]) || X.feet(at, [x + 0.5, y + 0.5])[0].d <= t) n++;
  assert(Math.abs(n / (A + L * t + Math.PI * t * t) - 1) < 0.004);
  assert(L * L > 4 * Math.PI * A);
}
for (let i = 0; i < 1000; i++) { const [a, b, c, d] = [rnd(), rnd(), rnd(), rnd()]; assert(Math.sqrt((a + c) * (b + d)) >= Math.sqrt(a * b) + Math.sqrt(c * d) - 1e-12); }

// Wilkinson
{
  const z = X.zeros(-(2 ** -23));
  const known = [1, 2, 3, 4, 5, 6.00001, 6.9997, 8.00727, 8.91725, 20.84691];
  for (const r of known) assert(z.some(([x, y]) => Math.abs(x - r) < 2e-5 && Math.abs(y) < 1e-6), `${r}`);
  for (const [x, y] of [[10.09527, 0.6435], [11.79363, 1.65233], [13.99236, 2.51883], [16.73074, 2.81262], [19.50244, 1.94033]]) assert(z.some((p) => Math.hypot(p[0] - x, p[1] - y) < 2e-5));
  assert(2 ** -23 / 210 < 1e-9);
  near(X.speed(1) * fact(19), 1, 1e-9);
  const top = X.speed(16);
  near(top / (16 ** 19 / (fact(15) * fact(4))), 1, 1e-9);
  assert(top > 2.4e9 && top * 1e-7 > 200);
  for (let r = 1; r <= 20; r++) { assert(X.speed(r) <= top); if (r <= 3) assert(X.speed(r) < 1e-5); assert.equal(X.speed(r) > 3e8, r >= 13 && r <= 19, `${r} ${X.speed(r)}`); }
  let was = 0;
  const first = [];
  for (const k of [45, 40, 36, 34, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23]) {
    const w = X.zeros(-(2 ** -k)), off = w.filter(([, y]) => Math.abs(y) > 1e-4);
    assert(off.length % 2 === 0 && off.length >= was, `${k} ${off.length}`);
    if (off.length && !was) first.push(...off);
    was = off.length;
    near(w.reduce((s, p) => s + p[0], 0), 210 + 2 ** -k, 1e-6);
  }
  assert.equal(was, 10);
  console.log("first to leave", first.map((p) => p.map((v) => v.toFixed(3)).join(" ")).join(" | "));
}

// folding, sand, and the last problems
{
  const n = 7, z = (x) => { const u = (x * n) % 2; return Math.min(u, 2 - u) / n; };
  for (let i = 0; i < 500; i++) { const x = rnd(); assert(z(x) >= 0 && z(x) <= 1 / n + 1e-12); }
}
for (const { at } of Object.values(X.plates))
  for (let i = 0; i < 400; i++) {
    const p = [rnd(60, 640), rnd(40, 400)], w = X.nearest(at, p, 3);
    if (!X.inside(at, p) || w.length > 1) continue;
    const f = w[0], u = [(p[0] - f.n[0]) / f.d, (p[1] - f.n[1]) / f.d], e = 1e-4, g = [0, 1].map((k) => (X.feet(at, [p[0] + e * (1 - k), p[1] + e * k])[0].d - f.d) / e);
    if (f.d > 1) near(g[0], u[0], 1e-3), near(g[1], u[1], 1e-3);
  }
{
  const [a, b, c, d] = [3, 4, 5, 6];
  let best = 0, sum = 0;
  for (let e = 1.01; e < 7; e += 1e-4) {
    const x = (a * a + b * b - e * e) / (2 * a * b), y = (c * c + d * d - e * e) / (2 * c * d);
    if (Math.abs(x) > 1 || Math.abs(y) > 1) continue;
    const A = (a * b * Math.sqrt(1 - x * x) + c * d * Math.sqrt(1 - y * y)) / 2;
    if (A > best) (best = A), (sum = Math.acos(x) + Math.acos(y));
  }
  near(sum, Math.PI, 1e-3);
}
near(1 + Math.sqrt(3), 2.7320508, 1e-6), near(2 * Math.SQRT2, 2.8284271, 1e-6), near((2 * Math.PI) / 180, 0.0349, 1e-4), near(Math.sqrt(3) / 2, 0.866, 1e-4);
