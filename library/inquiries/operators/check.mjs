// By numbers: what the pieces and the text say.
import assert from "node:assert/strict";
import * as X from "./math.js";
const near = (a, b, e = 1e-9) => assert(Math.abs(a - b) < e, `${a} is not ${b}`);
const rnd = (() => { let s = 4711; return (a = 0, b = 1) => ((s = (s * 48271) % 2147483647), a + ((b - a) * s) / 2147483647); })();
const sum = (l) => l.reduce((a, b) => a + b, 0);

// forecasts
for (let n = 1; n <= 10; n++) {
  const a = X.factors(n), x = a.map(() => rnd(-1, 1));
  near(sum(a.map((v, i) => v * x[i])), X.through(x, n + 1), 1e-6);
  assert.equal(sum(a.map(Math.abs)), 2 ** n - 1);
}
assert.deepEqual(X.factors(3), [1, -3, 3]), assert.deepEqual(X.factors(4), [-1, 4, -6, 4]);

// row sums and column sums
for (let t = 0; t < 200; t++) {
  const m = Array.from({ length: 3 }, () => Array.from({ length: 3 }, () => rnd(-1, 1))), row = Math.max(...m.map((r) => sum(r.map(Math.abs)))), col = Math.max(...[0, 1, 2].map((j) => sum(m.map((r) => Math.abs(r[j])))));
  let best = 0;
  for (let s = 0; s < 8; s++) { const x = [0, 1, 2].map((i) => ((s >> i) & 1 ? 1 : -1)); best = Math.max(best, ...m.map((r) => Math.abs(sum(r.map((v, j) => v * x[j]))))); }
  near(best, row);
  const x = [rnd(-1, 1), rnd(-1, 1), rnd(-1, 1)];
  assert(sum(m.map((r) => Math.abs(sum(r.map((v, j) => v * x[j]))))) <= col * sum(x.map(Math.abs)) + 1e-12);
}

// the room
X.shape.forEach((r) => near(sum(r), 1, 1e-9));
{
  const lamp = [1.2, 2.9], E = X.direct(lamp, 0.7), b = X.echo(lamp, 0.7, 300), again = X.bounce(b, 0.7);
  b.forEach((v, i) => near(v, E[i] + again[i], 1e-9));
  near(sum(X.patches.map((p) => X.angle(lamp, p))), 2 * Math.PI, 1e-9);
  assert(0.9 ** 50 < 0.01);
  const rho = X.patches.map((p) => (p.wall === 0 ? 1 : 0.6)), R = X.shape.map((r, i) => r.map((v) => v * rho[i]));
  near(Math.max(...R.map(sum)), 1), assert(Math.max(...X.mul(R, R).map(sum)) <= 0.6 + 1e-12);
}
{ // T(x, y) = (4y, x/16)
  const T = [[0, 4], [1 / 16, 0]], T2 = X.mul(T, T);
  assert.deepEqual(T2, [[0.25, 0], [0, 0.25]]);
}

// two machines
{
  const AB = X.mul(X.A, X.B), q = X.norm2(X.A), l = (4.5 + Math.sqrt(20)) / 2;
  assert.deepEqual(AB, [[4.25, 1], [1, 0.25]]);
  near(q, X.norm2(X.B)), near(q * q, l), near(q, 1 + Math.sqrt(5) / 2);
  assert(q > 2.118 && q < 2.119 && l > 4.486 && l < 4.487 && 4.5 - l > 0.013 && 4.5 - l < 0.014);
  near(l * l - 4.5 * l + 1 / 16, 0);
  let p = [[1, 0], [0, 1]], a = p;
  for (let i = 0; i < 40; i++) (p = X.mul(p, i % 2 ? X.A : X.B)), (a = X.mul(a, X.A));
  near(X.norm2(p) / q ** 40, 1, 0.1), assert(X.norm2(a) < 1e-9);
}
for (let n = 2; n < 10; n++) X.corner(n).forEach((r, i) => r.forEach((v, j) => assert.equal(v, i !== j ? 0 : i < n - 1 ? 1 : 1 - n)));

// averaging rules
{
  const size = (r, n) => { let s = 0, t = 0; for (let k = 1; k <= n; k++) (s += Math.abs(X.rules[r].m(n, k))), (t += X.rules[r].m(n, k)); return [s, t]; };
  for (const r of Object.keys(X.rules)) for (const n of [1, 2, 7, 100, 400]) near(size(r, n)[1], 1, 1e-9);
  near(size("mean", 400)[0], 1), near(size("late", 400)[0], 1), assert(size("wild", 400)[0] > 20);
  const make = (l, r) => Array.from({ length: X.N }, (_, i) => X.lists[l].x(i + 1, r));
  const end = (l, r) => X.apply(r, make(l, r)).at(-1);
  near(end("jump", "mean"), 0.5), near(end("calm", "mean"), 1, 0.02), near(end("calm", "first"), 1.5, 0.01), assert(end("enemy", "wild") > 5 && Math.abs(end("enemy", "mean")) < 0.4);
  console.log("ends", Object.keys(X.rules).map((r) => Object.keys(X.lists).map((l) => end(l, r).toFixed(3)).join(" ")).join(" | "));
}
for (let j = 1; j < 100; j++) assert(j ** 3 + j < (j + 1) ** 3);
{
  const c = X.strings.cubes.make();
  let s = 0;
  c.forEach((v, i) => { s += v; const t = Math.cbrt(i + 1) + 1e-9; assert(s <= t * (t + 1)); });
  for (const k of Object.keys(X.strings)) console.log(k, [1, 5, 50, 1000].map((n) => X.windows(X.strings[k].make(), n).map((v) => v.toFixed(3)).join("-")).join("  "));
}

// polynomials of a machine
near(X.top([1, 1, -1]), Math.sqrt(5), 1e-6);
for (let i = 0; i < 4000; i++) {
  const T = X.mul(X.machine(rnd(0, 6.3), rnd()), X.machine(rnd(0, 6.3), 1)), { a } = Object.values(X.polys)[i % 4];
  assert(X.norm2(T) <= 1 + 1e-9);
  assert(X.norm2(X.at(a, T)) <= X.top(a) + 1e-6);
}
{ // three machines
  let m = 0;
  for (let i = 0; i < 360; i++) for (let j = 0; j < 360; j++) {
    const z = [0, (i * Math.PI) / 180, (j * Math.PI) / 180].map((t) => [Math.cos(t), Math.sin(t)]), mu = ([a, b], [c, d]) => [a * c - b * d, a * d + b * c], ad = (...l) => l.reduce(([a, b], [c, d]) => [a + c, b + d], [0, 0]);
    const p = ad(...z.map((u) => mu(u, u)), mu([-2, 0], ad(mu(z[0], z[1]), mu(z[0], z[2]), mu(z[1], z[2]))));
    m = Math.max(m, Math.hypot(...p));
    if ((i * 7 + j) % 97 === 0) {
      const e = ad(...z), s = Math.hypot(...e), g = mu(mu(z[0], z[1]), z[2]), R = mu(mu(mu(e, e), e), [g[0], -g[1]])[0], d = (u, v) => (u[0] - v[0]) ** 2 + (u[1] - v[1]) ** 2;
      near(p[0] ** 2 + p[1] ** 2, s ** 4 + 16 * s * s - 8 * R, 1e-9), near(d(z[0], z[1]) * d(z[1], z[2]) * d(z[2], z[0]), 27 - 18 * s * s - s ** 4 + 8 * R, 1e-9);
    }
  }
  assert(m <= 5 + 1e-9 && m > 4.99);
  near(9 / Math.sqrt(3), 5.19615, 1e-5);
}

// the last problems
for (let n = 2; n < 9; n++) near(1 + 2 / (n - 1), -1 + (2 * n) / (n - 1), 1e-12);
{
  const f = (t) => { let s = 0, a = 1; for (let n = 0; n < 60; n++) (s += a), (a = (a * t) / ((n + 1) * 2 ** n)); return s; };
  for (const t of [0.5, 2, 7]) near((f(t + 1e-5) - f(t - 1e-5)) / 2e-5, f(t / 2), 1e-5);
  const x = Array.from({ length: 30 }, () => rnd(-1, 1)), a = x.map((_, i) => sum(x.slice(0, i + 1)) / (i + 1)), y = x.map((v, i) => (v + a[i]) / 2);
  a.forEach((v, i) => near(v, (2 * sum(y.slice(0, i + 1).map((w, k) => w * (k + 1)))) / ((i + 1) * (i + 2)), 1e-9));
}
