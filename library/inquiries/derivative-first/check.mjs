// By numbers: what the pieces and the text say.
import assert from "node:assert/strict";
import * as X from "./math.js";
const near = (a, b, e = 1e-9) => assert(Math.abs(a - b) <= e, `${a} is not near ${b}`);

// the tracks: only one of the four lengths stays the same
{
  const always = (which, side, l) => { for (let i = 200; i <= 700; i += 5) if (!X.reach(which, i)[side].some((d) => Math.abs(d - l) < 0.4)) return false; return true; };
  assert(always(1, "ahead", X.FRAME));
  for (const [w, s] of [[1, "behind"], [0, "ahead"], [0, "behind"]]) for (let l = 0; l < 900; l += 0.5) assert(!always(w, s, l));
}
// 2^x + 5^x against 3^x + 4^x
{
  let last = 0, turns = [];
  for (let x = -20.0005; x < 20; x += 0.001) {
    const s = Math.sign(2 ** x + 5 ** x - 3 ** x - 4 ** x);
    if (last && s !== last) turns.push(x);
    last = s;
  }
  assert.deepEqual(turns.map(Math.round), [0, 1]);
}
// the sums with four terms
assert.equal(X.zeros([-8, 14, -7, 1]), 3);
assert.equal(X.zeros([0, 0, 0, 0]), null);
assert.equal(X.zeros([1, -2, 1, 0]), 1);
assert.equal(X.zeros([0, 0, 3, 0]), 0);
for (let i = 0; i < 4000; i++) {
  const c = [0, 1, 2, 3].map((k) => ((i * [7, 11, 13, 17][k] + 5 * k) % 25) - 12), n = X.zeros(c), terms = c.filter(Boolean).length;
  if (n === null) continue;
  assert(n <= terms - 1);
  let turns = 0, last = 0;
  for (let u = 0.0005; u < 14; u += 0.001) {
    const s = Math.sign(c[0] + c[1] * u + c[2] * u * u + c[3] * u ** 3);
    if (s && last && s !== last) turns++;
    if (s) last = s;
  }
  if (i % 20 === 0) assert(turns <= n);
}
// differences
{
  near(Math.log2(3), 1.585, 1e-3);
  near(3 ** Math.log2(3), 5.7, 0.01);
  for (const a of [0.5, 1.3, 2.5]) {
    const k = Math.floor(a) + 1;
    let factor = 1;
    for (let j = 0; j < k; j++) factor *= a - j;
    for (const n of [1, 5, 100]) {
      const d = X.rows(a, n, 8, 3)[k][0], s = [factor * n ** (a - k), factor * (n + k) ** (a - k)].sort((p, q) => p - q);
      assert(d > s[0] - 1e-6 && d < s[1] + 1e-6);
    }
  }
}
// threads and ladder: no line goes above the curve, and the best one touches it
for (const { line, curve, best, end } of Object.values(X.frames)) {
  for (let i = 1; i < 40; i++) {
    const x = (end * i) / 40;
    near(X.over(line(best(x)), x), curve(x), 1e-9);
    for (let c = 0.01; c < 1; c += 0.01) assert(X.over(line(c), x) <= curve(x) + 1e-9);
  }
}
near(X.frames.ladder.curve(0.3) ** (2 / 3) + 0.3 ** (2 / 3), 1);
{
  const long = (t, p, q) => p / Math.cos(t) + q / Math.sin(t);
  for (const [p, q] of [[1, 1], [2, 0.7]]) {
    let m = Infinity;
    for (let t = 0.001; t < 1.57; t += 0.0001) m = Math.min(m, long(t, p, q));
    near(m, (p ** (2 / 3) + q ** (2 / 3)) ** 1.5, 1e-5);
  }
  near(2 ** 1.5, 2.83, 0.002);
}
// the staircase
for (let n = 0; n < 9; n++) {
  const p = X.stairs(n);
  let up = 0;
  for (let i = 1; i < p.length; i++) {
    const [a, b] = [p[i - 1], p[i]], w = b[0] - a[0], h = b[1] - a[1];
    if (Math.abs(h) < 1e-12) continue;
    near(w, 3 ** -n);
    near(h, 2 ** -n);
    up++;
  }
  assert.equal(up, 2 ** n);
}
// the ride
{
  const tick = Math.SQRT1_2, good = X.ride(-1, 0, [1, 1, -1, -1, -1, -1, 1, 1], tick);
  near(good.far, 1);
  near(Math.max(...good.speeds), Math.SQRT2);
  near(X.ride(-1, 2, [-1, -1, -1], tick).far, 1, 0.01);
  // no pattern with the start in steps beats the bound in the middle of the ride
  for (let m = 0; m < 3 ** 8; m += 1) {
    const p = Array.from({ length: 8 }, (_, i) => (Math.floor(m / 3 ** i) % 3) - 1);
    for (const x of [-1, -0.5, 0, 0.5]) for (const v of [-0.5, 0, 0.5, 1, 1.4, 2]) {
      const r = X.ride(x, v, p, tick);
      if (r.far <= 1 + 1e-9) for (const k of [2, 3, 4, 5, 6]) assert(Math.abs(r.speeds[k]) <= Math.SQRT2 + 1e-9);
      if (r.far <= 1 + 1e-9) assert(Math.max(...r.speeds.slice(0, 5).map(Math.abs)) <= 2 + 1e-9);
    }
  }
}
// zeros of the slope: inside, and with the same centre
for (let k = 1; k < 300; k++) {
  const n = 2 + (k % 5), z = Array.from({ length: n }, (_, i) => [Math.sin(k * 12.9 + i * 78.2) * 1.5, Math.sin(k * 3.7 + i * 41.3)]), w = X.slopeZeros(z), h = X.hull(z);
  assert.equal(w.length, n - 1);
  for (const c of [0, 1]) near(z.reduce((s, p) => s + p[c], 0) / n, w.reduce((s, p) => s + p[c], 0) / (n - 1), 1e-7);
  for (const p of w) for (let i = 0; i < h.length; i++) {
    const a = h[i], b = h[(i + 1) % h.length];
    assert((b[0] - a[0]) * (p[1] - a[1]) - (b[1] - a[1]) * (p[0] - a[0]) >= -1e-7);
  }
}
// polynomials that are whole at whole numbers
for (let x = -9; x < 10; x++) assert(Number.isInteger((x * (x + 1)) / 2) && Number.isInteger((x ** 3 - x) / 6));
// three corners with equal sides
for (const w of X.slopeZeros([0, 1, 2].map((k) => [0.3 + Math.cos(1 + (k * 2 * Math.PI) / 3), Math.sin(1 + (k * 2 * Math.PI) / 3)]))) near(Math.hypot(w[0] - 0.3, w[1]), 0, 1e-5);
console.log("derivative-first: all numbers agree");
