// By numbers: what the pieces and the text say.
import assert from "node:assert/strict";
import * as X from "./math.js";
const near = (a, b, e) => assert(Math.abs(a - b) <= e, `${a} is not near ${b}`);

// walks
const run = (f, x, n) => {
  for (let i = 0; i < n; i++) x = f(x);
  return x;
};
near(run(Math.cos, 0, 100), 0.7390851332, 1e-10);
near(run(Math.sin, 1, 10), 0.46, 0.005);
near(run(Math.sin, 1, 100), 0.169, 0.0005);
near(run(Math.sin, 1, 1000), 0.0546, 0.00005);
const need = (q, c) => Math.ceil(Math.log((1e-10 * (1 - q)) / c) / Math.log(q));
assert.deepEqual([need(Math.sin(1), 1), need(0.0934, 0.0934), need(0.967, 0.967)], [145, 9, 787]);
const count = (f, x, p) => {
  let n = 0;
  while (Math.abs(x - p) > 1e-10) (x = f(x)), n++;
  return n;
};
assert.equal(count(Math.cos, 1, 0.7390851332151607), 55);
const K = (M) => (E) => M + 0.967 * Math.sin(E), Nk = (M) => (E) => E - (E - 0.967 * Math.sin(E) - M) / (1 - 0.967 * Math.cos(E));
near(X.kepler(1, 0.967), 1.911, 0.001);
assert.deepEqual([count(K(1), 1, X.kepler(1, 0.967)), count(K(0.1), 0.1, X.kepler(0.1, 0.967)), count(Nk(0.1), 1, X.kepler(0.1, 0.967))], [20, 64, 4]);
assert.equal(X.presses(1.15), null);
assert(X.presses(2.4) < X.presses(2) && X.presses(2.4) < X.presses(3));
for (const r of [3.1, 3.3, 3.44]) {
  const a = run((x) => r * x * (1 - x), 0.2, 20000), b = r * a * (1 - a);
  near(a + b, (r + 1) / r, 1e-6);
  near(a * b, (r + 1) / r ** 2, 1e-6);
  near(r * r * (1 - 2 * a) * (1 - 2 * b), 4 + 2 * r - r * r, 1e-5);
}
{
  const N = 300, h = 1 / N;
  let y = Array(N + 1).fill(5);
  for (let i = 0; i < 25; i++) y = X.integrate((t, v) => v, 1, y, h);
  near(y[N], Math.E, 1e-4);
}
for (const m of Object.values(X.machines)) for (const f of m) assert(X.factor(f) < 0.9);
// walks of the centre stay on the sheet (other points may fall outside, and the piece says so)
for (const m of Object.values(X.machines)) {
  let p = [0.5, 0.5];
  for (let i = 0; i < 20000; i++) {
    p = X.apply(m[Math.floor(Math.random() * m.length)], p);
    assert(p.every((v) => v > -0.001 && v < 1.001), p.join());
  }
}
assert.equal(X.basin(2, 0.01)[0], 0);
assert.deepEqual([X.basin(1, 0), X.basin(-0.5, 0), X.basin(0, 0)], [[0, 0], [0, 1], [-1, 0]]);
// close to a zero of z³ - 1 a step cuts the error to less than half
for (let i = 0; i < 2000; i++) {
  const t = (Math.PI * i) / 1000, s = 0.1249 * ((i % 7) + 1) / 7, x = 1 + s * Math.cos(t), y = s * Math.sin(t);
  const x2 = x * x - y * y, y2 = 2 * x * y, q = 3 * (x2 * x2 + y2 * y2);
  assert(Math.hypot((2 * x) / 3 + x2 / q - 1, (2 * y) / 3 - y2 / q) < s / 2);
}
// the cosine from 1: what the slope predicts, and what happens
{
  const p = 0.7390851332151607, s = Math.sin(p), e = 1 - p;
  assert(e * s ** 54 > 1e-10 && e * s ** 55 < 1e-10);
  near(Math.abs(run(Math.cos, 1, 54) - p), 1.45e-10, 1e-12);
  near(Math.abs(run(Math.cos, 1, 55) - p), 0.98e-10, 1e-12);
}
