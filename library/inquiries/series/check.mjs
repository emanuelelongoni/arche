// By numbers: what the pieces and the text say.
import assert from "node:assert/strict";
import * as X from "./math.js";
const near = (a, b, e = 1e-9) => assert(Math.abs(a - b) <= e, `${a} is not near ${b}`);
const P = X.purses;

// the coins after the number n, and the total
for (const k of ["halves", "thirds", "squares", "mixed"]) for (let n = 0; n < 12; n++) near(P[k].after(n), X.sum(k === "squares" ? 200000 : 60, (i) => (i > n ? P[k].coin(i) : 0)) + (k === "squares" ? 1 / 200000 : 0), 1e-9);
// which coins leave a hole
for (let n = 1; n < 25; n++) {
  assert(P.halves.coin(n) <= P.halves.after(n) + 1e-15);
  near(P.thirds.coin(n), 2 * P.thirds.after(n), 1e-15);
  if (n < 12) assert.equal(P.squares.coin(n) > P.squares.after(n), n === 1);
  if (n < 20) assert.equal(P.mixed.coin(n) > P.mixed.after(n) + 1e-15, n % 2 === 0);
}
// taking what fits
for (let i = 1; i < 100; i++) {
  assert(X.pay(P.halves.coin, i / 100, 45).rest < 1e-12);
  assert(X.pay(P.harmonic.coin, i / 20, 20000).rest < 1e-3);
}
{
  const { taken } = X.pay(P.harmonic.coin, Math.PI, 30);
  assert.deepEqual(taken.slice(0, 13), [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 27]);
}
// a fraction below 1 is paid with at most p coins, the number above the line falls
for (let q = 2; q < 40; q++) for (let p = 1; p < q; p++) {
  let a = BigInt(p), b = BigInt(q), c = 0, last = 0n;
  while (a) {
    const n = (b + a - 1n) / a;
    assert(n > last);
    assert(a * n - b < a);
    [a, b, last] = [a * n - b, b * n, n];
    c++;
  }
  assert(c <= p);
}
// patience
{
  let s = 0, n = 0;
  for (const [m, want] of [[2, 4], [3, 11], [5, 83], [10, 12367]]) {
    while (s <= m) s += 1 / ++n;
    assert.equal(n, want);
    assert.equal(X.patience[m].replace("\\,", ""), `${want}`);
  }
  const g = 0.5772156649015329;
  near(Math.exp(20 - g) / 272400600, 1, 1e-8);
  near(Math.exp(100 - g) / 1.5e43, 1, 0.01);
}
// stretches: thirds, squares, and the purse that is both
for (let n = 0; n < 8; n++) {
  const s = X.stretches(P.thirds, n);
  assert.equal(s.length, 2 ** n);
  near(s.reduce((t, [a, b]) => t + b - a, 0), (2 / 3) ** n / 2);
}
assert.equal(X.stretches(P.squares, 8).length, 2);
{
  let A = new Set([0]);
  for (let k = 1; k <= 6; k++) {
    A = new Set([...A].flatMap((a) => [0, 2, 3, 5].map((e) => 4 * a + e)));
    for (let m = (2 * (4 ** k - 1)) / 3; m < 4 ** k; m++) assert(A.has(m));
    const s = X.stretches(P.mixed, 2 * k);
    assert(s.some(([a, b]) => a <= 2 / 3 && b >= 1));
    assert(!s.some(([a, b]) => b > 5 / 12 + 1e-9 && a < 0.5 - 1e-9));
    if (k > 2) assert(s.length > 4);
  }
}
// signs: the average square, going towards a number, the pile
{
  const a = [1, 0.7, 0.4, 0.33, 2, 0.1], sums = [];
  for (let m = 0; m < 64; m++) sums.push(a.reduce((s, v, i) => s + ((m >> i) & 1 ? v : -v), 0));
  near(sums.reduce((s, v) => s + v * v, 0) / 64, a.reduce((s, v) => s + v * v, 0));
  for (const x of [0, 1, -3, Math.PI, 6]) {
    let s = 0;
    for (let n = 1; n < 200000; n++) s += s <= x ? 1 / n : -1 / n;
    near(s, x, 1e-3);
  }
  const b = [1, 1.3, 1, 2.2, 1.1, 1, 1.7, 1, 1.01, 1.5], all = [];
  for (let m = 0; m < 1024; m++) all.push(b.reduce((s, v, i) => s + ((m >> i) & 1 ? v : -v), 0));
  for (const u of all) assert(all.filter((v) => v >= u && v < u + 2).length <= 252);
  let c = 1;
  for (let i = 1; i <= 50; i++) c = (c * (50 + i)) / i / 4;
  assert(c < 0.08 && c > 0.079);
}
// rhythm
for (const [p, q] of [[1, 1], [2, 1], [1, 4], [3, 2], [6, 5]]) near(X.mixed(p, q, (p + q) * 40000).at(-1), X.value(p, q), 1e-4);
near(X.value(1, 4), 0);
// arrows: sum zero, length 1, bad in the given order, good in some order
{
  const n = X.arrows.length, all = X.arrows.map((_, i) => i);
  X.arrows.forEach((v) => near(Math.hypot(...v), 1));
  near(Math.hypot(...X.walk(all).at(-1)), 0);
  assert(X.far(all) > 3);
  const find = (order) => (order.length === n ? order : all.filter((i) => !order.includes(i)).map((i) => [...order, i]).filter((o) => X.far(o) <= 1.119).reduce((got, o) => got ?? find(o), null));
  assert(find([]));
}
// the heirs, and the coins 1/n!
near(X.sum(40, (k) => 0.5 ** (2 * k - 1)), 2 / 3);
near(X.sum(40, (k) => 2 * 0.25 ** k), 2 / 3);
// a golden purse: how many different amounts
{
  const f = (1 + Math.sqrt(5)) / 2;
  let A = new Set(["0,0"]);
  for (let n = 1; n <= 16; n++) {
    // a + bφ, times φ, and one more or not
    A = new Set([...A].flatMap((k) => { const [a, b] = k.split(",").map(Number); return [`${b},${a + b}`, `${b + 1},${a + b}`]; }));
    assert(A.size <= 7 * f ** n);
    assert((2 ** n) / A.size > (2 / f) ** n / 7);
  }
}
// always turning
for (const deg of [1, 30, 180, 200]) {
  const w = (deg * Math.PI) / 180, R = 1 / Math.sin(w / 2);
  let x = 0, y = 0, u = 0, v = 0, at;
  for (let n = 1; n <= 40000; n++) {
    u += Math.cos(n * w), v += Math.sin(n * w), x += Math.cos(n * w) / n, y += Math.sin(n * w) / n;
    assert(Math.hypot(u, v) <= R + 1e-6);
    if (n === 1000) at = [x, y];
    if (n > 1000) assert(Math.hypot(x - at[0], y - at[1]) <= (2 * R) / 1001 + 1e-9);
  }
}
