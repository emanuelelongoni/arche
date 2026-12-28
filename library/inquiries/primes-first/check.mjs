// By numbers: what the pieces and the text say.
import assert from "node:assert/strict";
import * as X from "./math.js";
const near = (a, b, e) => assert(Math.abs(a - b) <= e, `${a} is not ${b}`), same = assert.deepEqual;
const TOP = 1e6, P = [], small = new Uint8Array(TOP + 1);
for (let p = 2; p <= TOP; p++) if (!small[p]) { P.push(p); for (let m = p * p; m <= TOP; m += p) small[m] = 1; }
same(P.slice(0, 30), X.primesUpTo(113));
const pi = (x) => { let a = 0, b = P.length; while (a < b) { const c = (a + b) >> 1; P[c] <= x ? (a = c + 1) : (b = c); } return a; };
const LN2 = Math.log(2);

// bricks
same([100, 1000, 1e6].map((N) => X.reach(N, [2, 3, 5, 7])), [46, 141, 1273]);
assert.equal(X.reach(1e6, [2, 3]), 142);
assert.equal(X.reach(1e6, X.primesUpTo(29)), 14697);
const five = X.primesUpTo(47);
for (const a of five) for (const b of five) for (const c of five) for (const d of five) if (a < b && b < c && c < d) assert(X.reach(100, [a, b, c, d]) <= 46);
assert(2 ** 20 > 1e6 && 2 ** 19 < 1e6 && 3 ** 13 > 1e6 && 3 ** 12 < 1e6);
near(Math.log2(1e6) / 2, 9.965, 0.004);
same([1000, 1e6].map(pi), [168, 78498]);
for (let N = 1; N < 3000; N++) assert(N <= 2 ** pi(N) * Math.sqrt(N));

// the bill
let f = 1n;
for (let m = 2n; m <= 100n; m++) f *= m;
assert.equal(String(f).length, 158);
assert.equal(String(f).match(/0+$/)[0].length, 24);
assert.equal(X.inFactorial(100, 5), 24);
near(X.lnFactorial(100), 363.7, 0.05);
near(100 * Math.log(100) - 100, 360.5, 0.05);
near(LN2, 0.693, 0.001);
near(Math.log(101) / 100, 0.046, 0.0005);
same([2, 3, 5, 53].map((p) => +((100 * X.inFactorial(100, p) * Math.log(p)) / X.lnFactorial(100)).toFixed(1)), [18.5, 14.5, 10.6, 1.1]);
for (let n = 2; n <= 300; n++) near(X.primesUpTo(n).reduce((s, p) => s + X.inFactorial(n, p) * Math.log(p), 0), X.lnFactorial(n), 1e-8);

// both accounts, T and the count, at every whole number
let i = 0, T = 0, S = 0, Q = 0, R = 0;
for (let n = 1; n <= TOP; n++) {
  if (P[i] === n) { const l = Math.log(n); T += l; S += l / n; Q += l / (n - 1); R += 1 / n; i++; }
  const l = Math.log(n);
  if (!(Q > l - 1 && Math.abs(S - l) < 3 && S > Math.log(n + 1) - 3 && T < 2.8 * n)) assert.fail(`the account at ${n}`);
  if (n >= 2 && !(i <= (7 * n) / l && i >= Math.max(n / l, (n + 1) / Math.log(n + 1)) / 3)) assert.fail(`the count at ${n}`);
}
near(S, 12.48, 0.005), near(Math.log(1e6), 13.82, 0.005), near(R, 2.89, 0.005);
let c = 0;
for (let m = 2; m < 3e6; m++) c += Math.log(m) / (m * (m - 1));
near(c, 1.2577, 0.0002);
near(1e6 / Math.log(1e6) / 3, 24127, 1), near((7e6) / Math.log(1e6), 506680, 10);
assert(Math.log(404) > 6 && Math.log(403) < 6);

// the middle number
for (let n = 1; n <= 500; n++) {
  let b = 0;
  for (const p of X.primesUpTo(2 * n)) {
    const e = X.inMiddle(n, p);
    b += e * Math.log(p);
    assert(p ** e <= 2 * n);
    if (p > n) assert.equal(e, 1);
    if (n >= 3 && 3 * p > 2 * n && p <= n) assert.equal(e, 0);
    if (p * p > 2 * n) assert.equal(e, Math.floor((2 * n) / p) % 2);
  }
  assert(b < 2 * n * LN2 && b >= 2 * n * LN2 - Math.log(2 * n) - 1e-9);
  assert(pi(2 * n) >= (2 * n * LN2) / Math.log(2 * n) - 1);
  assert(P.some((p) => p > n && p <= 2 * n));
}

// without carrying
same([X.times(3, 3), X.times(3, 5), X.times(3, 6), X.times(3, 7), X.times(3, 4), X.times(2, 7)], [5, 15, 10, 9, 12, 14]);
const own = X.plainPrimes(13), by = (n) => [...own].filter((p) => X.size(p) === n).length;
same([...own].slice(0, 7), [2, 3, 7, 11, 13, 19, 25]);
same([1, 2, 3, 4, 5, 6, 7, 8, 12].map(by), [2, 1, 2, 3, 6, 9, 18, 30, 335]);
same(X.countPlain(12).slice(1), [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12].map(by));
same([1, 2, 3, 4, 5, 6, 7, 8].map((n) => P.filter((p) => p >= 2 ** n && p < 2 ** (n + 1)).length), [2, 2, 2, 5, 7, 13, 23, 43]);
X.countPlain(40).forEach((N, n) => n && assert(n * N <= 2 ** n && n * N > 2 ** n - 2 * 2 ** (n / 2) && N > 0));
for (let a = 1; a < 40; a++) for (let b = 1; b < 40; b++) {
  assert.equal(X.size(X.times(a, b)), X.size(a) + X.size(b)), assert.equal(X.times(a, b), X.times(b, a));
  for (let d = 0; d < 9; d++) assert.equal(X.times(a, b ^ d), X.times(a, b) ^ X.times(a, d));
}

// shuffles: all of seven cards
const all = (n) => (n ? all(n - 1).flatMap((a) => Array.from({ length: n }, (_, j) => [...a.slice(0, j), n - 1, ...a.slice(j)])) : [[]]);
const seen = Array(8).fill(0);
for (const a of all(7)) for (const z of X.cycles(a)) seen[z.length]++;
same(seen.slice(1), [1, 2, 3, 4, 5, 6, 7].map((k) => 5040 / k));
near(1 / 6 + 1 / 7 + 1 / 8 + 1 / 9 + 1 / 10, 0.6456, 0.0001);
const big = (N) => P.filter((p) => p * p > N && p <= N).reduce((s, p) => s + Math.floor(N / p), 0) / N;
near(big(100), 0.54, 0.001), near(big(1e4), 0.628, 0.001), near(big(1e6), 0.656, 0.001);

// the table
same([10, 20, 100, 1000].map((N) => X.inTable(N).size), [42, 152, 2906, 248083]);
const O = X.factorCounts(1e5), W = new Uint8Array(1e5 + 1);
for (const p of P) for (let m = p; m <= 1e5; m += p) W[m]++;
let A = 0, sum = 0, sq = 0, more = 0;
for (let m = 1; m <= 1e5; m++) (sum += W[m]), (sq += W[m] ** 2), (more += O[m] - W[m]);
for (const p of P) if (p <= 1e5) A += 1 / p;
assert(sum / 1e5 <= A && sum / 1e5 >= A - 1 && more < 1e5 && sq - 2 * A * sum + 1e5 * A * A <= 3 * A * 1e5);
near(1 - (1 + Math.log(LN2)) / LN2, 0.086, 0.0005), near((11 / 8) * LN2, 0.953, 0.0005);
for (const N of [10, 100]) { const h = X.hills(N); near(h.all.reduce((a, b) => a + b), 1, 1e-9), near(h.fields.reduce((a, b) => a + b), 1, 1e-9); }

// where they are, and the four problems
for (let n = 1; n <= 200; n++) {
  const left = new Set(Array.from({ length: 2 * n }, (_, j) => j + 1));
  for (let k = 2 * n; k > 0; ) { const p = P.find((q) => q > k); assert(p < 2 * k || k === 1); for (let j = p - k; 2 * j < p; j++) assert(left.delete(j) && left.delete(p - j)); k = p - k - 1; }
  assert.equal(left.size, 0);
}
const rings = (n) => { let s = 0; for (let v = 0; v < 2 ** n; v++) { let w = v, d = 0; do (w = (w >> 1) | ((w & 1) << (n - 1))), d++; while (w !== v); if (d === n) s++; } return s / n; };
same([1, 2, 3, 4, 5, 6, 7, 8].map(rings), [2, 1, 2, 3, 6, 9, 18, 30]);
const E = [1, ...Array.from({ length: 200 }, (_, j) => 2 * j + 2)], made = new Set(E.flatMap((a) => (a > 1 ? E.filter((b) => b > 1).map((b) => a * b) : [])));
E.slice(1).forEach((e) => assert.equal(!made.has(e), e % 4 === 2));
