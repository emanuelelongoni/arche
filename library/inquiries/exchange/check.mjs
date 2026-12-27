// By numbers: what the pieces and the text say.
import assert from "node:assert/strict";
import * as X from "./math.js";
const near = (a, b, e = 1e-9) => assert(Math.abs(a - b) < e, `${a} is not ${b}`);
const sum = (n, f, from = 1) => { let s = 0; for (let i = n; i >= from; i--) s += f(i); return s; };
const area = (f, a, b, n = 2000) => { const h = (b - a) / n; let s = f(a) + f(b); for (let i = 1; i < n; i++) s += (i % 2 ? 4 : 2) * f(a + i * h); return (s * h) / 3; };
const P4 = Math.PI / 4, basel = Math.PI ** 2 / 6;

// the urn: ten in, one out, and what is there at noon
for (const r in X.rules) {
  let was = new Set();
  for (let n = 1; n <= 60; n++) {
    const now = new Set(Array.from({ length: 700 }, (_, i) => i + 1).filter((k) => X.inUrn(r, k, n)));
    assert.equal(now.size, 9 * n);
    for (let k = 10 * n - 9; k <= 10 * n; k++) was.add(k);
    const out = [...was].filter((k) => !now.has(k));
    assert.equal(out.length, 1);
    const old = [...was];
    assert.equal(out[0], r === "low" ? Math.min(...old) : r === "high" ? Math.max(...old) : Math.min(...old.filter((k) => k > 7)));
    was = now;
  }
}

// the evening
for (let n = 0; n <= 10; n++) {
  const e = X.evening(n);
  assert.equal(e.won, e.lost);
  assert.equal(e.winners + e.losers, 1024);
  near((1 - 2 ** -n) - (2 ** n - 1) / 2 ** n, 0);
}
for (let k = 1; k < 20; k++) assert.equal(2 ** (k - 1) - sum(k - 1, (i) => 2 ** (i - 1)), 1);

// contrast
for (const x of [0.1, 0.4, 0.49, 0.6]) for (let n = 0; n < 6; n++) near(X.contrast(x, n) / (1 - X.contrast(x, n)), (x / (1 - x)) ** (2 ** n), 1e-6 * (1 + (x / (1 - x)) ** (2 ** n)));
for (let n = 0; n <= 12; n++) near(X.contrast(X.late(n), n), 0.25), assert(X.late(n) < 0.5);
near((1 * 2) / (1 + 4), 2 / 5);

// the bank
for (const x of [0, 0.5, 1, 3]) {
  near((1 + x / 1e7) ** 1e7, Math.exp(x), 1e-3);
  for (const n of [1, 2, 7, 30]) { let a = 1, c = 1; for (let k = 1; k <= n; k++) (a *= ((n - k + 1) * x) / (n * k)), (c *= x / k), assert(a <= c + 1e-12); }
}

// the lake
for (let j = 0; j <= 10; j++) {
  const L = X.lamps(j), D = X.lake(j);
  near(X.light(L), Math.PI ** 2 / 4, 1e-8);
  near(Math.PI * D, 2 * 2 ** j);
  for (const [x, y] of L) near(Math.hypot(x, y - D / 2), D / 2, 1e-9 * D + 1e-9);
  L.forEach(([x, y], i) => {
    const s = Math.min(2 * i + 1, 2 * 2 ** j - 2 * i - 1);
    near(Math.hypot(x, y), D * Math.sin(s / D), 1e-7);
    assert(1 / (x * x + y * y) <= Math.PI ** 2 / (4 * s * s) + 1e-9);
  });
  const big = X.lamps(j + 1), two = L.flatMap((P) => X.twoLamps(j, P));
  assert.equal(two.length, big.length);
  for (const p of two) assert(big.some((q) => Math.hypot(p[0] - q[0], p[1] - q[1]) < 1e-6));
  for (const P of L) near(X.light([P]), X.light(X.twoLamps(j, P)), 1e-8);
}
near(sum(1e6, (k) => 1 / k ** 2) + 1 / (1e6 + 0.5), basel, 1e-9);
near(sum(1e5, (k) => 1 / (2 * k - 1) ** 2) + 1 / (4e5), (Math.PI ** 2) / 8, 1e-6);

// the stick, sorted in three ways
for (const by of ["m", "k", "root"]) {
  const g = X.stick(by, 1e-4);
  const all = by === "m" ? g.reduce((s, x) => s + x[1], 0) : 0;
  if (by === "m") near(all, 1 - 1 / 100, 2e-4);
  for (const [, long, list] of g) assert(list.reduce((s, p) => s + p[2], 0) <= long + 1e-9);
}
near(sum(40, (k) => sum(3000, (m) => m ** -k, 2) + 3000.5 ** (1 - k) / (k - 1), 2), 1, 1e-6);
const k = X.stick("k", 1e-3);
[basel - 1, 0.2020569, 0.0823232].forEach((v, i) => near(k[i][1], v, 1e-6));
{
  const M = 4e6, q = new Set();
  for (let r = 2; r * r <= M; r++) for (let p = r * r; p <= M; p *= r) q.add(p);
  const list = [...q].sort((a, b) => a - b);
  assert.deepEqual(list.slice(0, 12), [4, 8, 9, 16, 25, 27, 32, 36, 49, 64, 81, 100]);
  near(list.reduce((s, p) => s + 1 / (p - 1), 0), 1, 1e-3);
  assert.equal(X.root(64), 2), assert.equal(X.root(36), 6), assert.equal(X.root(12), 12);
}

// slices, waves, the bad corner
for (const R of [1, 5, 20]) {
  const v = area((x) => (x ? Math.sin(x) / x : 1), 0, R, 20000);
  assert(Math.abs(v - Math.PI / 2) <= 1 / R);
  for (const y of [0, 0.3, 2]) near(area((x) => Math.exp(-x * y) * Math.sin(x), 0, R, 20000), (1 - Math.exp(-R * y) * (Math.cos(R) + y * Math.sin(R))) / (1 + y * y), 1e-7);
}
for (const [a, b] of [[0.3, 0.2], [0.1, 0.4], [0.5, 0.5]]) near(area((x) => area((y) => X.loaf(x, y), b, 1, 400), a, 1, 400), X.rest(a, b), 1e-6);
for (const x of [0.2, 0.7]) near(area((y) => X.loaf(x, y), 0, 1, 20000), 1 / (1 + x * x), 1e-6);
near(X.rest(1e-4, 1e-9), P4, 1e-3), near(X.rest(1e-9, 1e-4), -P4, 1e-3), near(X.rest(1e-6, 1e-6), 0, 1e-3);
near(X.rest(0.05, 0.002), P4 - X.theta(0.05, 0.002), 0.06);

// four corners
{
  const F = (x, y) => (x || y ? (x * y * (x * x - y * y)) / (x * x + y * y) : 0), d = 1e-6;
  for (const y of [0, 0.4, -1]) near((F(d, y) - F(-d, y)) / (2 * d), -y, 1e-5), near((F(y, d) - F(y, -d)) / (2 * d), y, 1e-5);
}

// slopes
near(sum(80, (i) => i / 2 ** i), 2), near(sum(120, (i) => i * i / 2 ** i), 6);
for (const x of [0.2, 0.5, -0.4]) near(sum(200, (i) => i * i * x ** (i - 1)), (1 + x) / (1 - x) ** 3), near(sum(200, (i) => i * x ** (i - 1)), 1 / (1 - x) ** 2);
{
  const s = (x) => Math.abs(x - Math.round(x)), T = (x) => sum(40, (i) => s(2 ** i * x) / 2 ** i, 0);
  for (const x of [0, 0.3, 0.7123, 0.5]) {
    let was = 0;
    for (let n = 1; n < 20; n++) {
      const u = Math.floor(x * 2 ** n) / 2 ** n, v = u + 2 ** -n, q = (T(v) - T(u)) / (v - u);
      near(q, Math.round(q), 1e-6), near(Math.abs(q - was), 1, 1e-6), (was = q);
    }
  }
}

// the nail
for (const N of [2, 10, 101]) {
  near(X.mean(N, 2, 0), 0), near(X.mean(N, 2, 1e-7), 0, 1e-4);
  for (const h of [0.1, 0.5]) near(X.mean(N, 0, h), Math.tanh(h), 1e-9);
  for (const h of [0, 0.05, 0.3]) assert(X.chances(N, 2, h).reduce((s, p, i) => s + (Math.abs((2 * i) / N - 1) <= 0.5 ? p : 0), 0) <= Math.exp(-0.05 * N));
}
for (const h of [0.2, 0.05, 0.01]) for (const c of [10, 20]) assert(X.mean(Math.round(c / h), 2, h) > 0.4);
assert(X.mean(2000, 0.9, 0.001) < 0.05);

// a power of itself, the missing light, nothing in common
near(area((x) => (x ? x ** -x : 1), 0, 1, 200000), sum(20, (n) => n ** -n), 1e-5), near(sum(20, (n) => n ** -n), 1.291285997, 1e-8);
for (const m of [1, 2, 5]) near(sum(200000, (n) => (n === m ? 0 : 1 / (m * m - n * n))), -3 / (4 * m * m), 1e-5);
{
  const N = 1500, gcd = (a, b) => (b ? gcd(b, a % b) : a);
  let c = 0;
  for (let a = 1; a <= N; a++) for (let b = 1; b <= N; b++) c += gcd(a, b) === 1;
  near(c / N / N, 6 / Math.PI ** 2, 1e-3), near(6 / Math.PI ** 2, 0.6079, 1e-4);
}
near(Math.LN2, 0.6931, 1e-4);
