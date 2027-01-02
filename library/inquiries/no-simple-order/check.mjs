// By numbers: what the pieces and the text say.
import assert from "node:assert/strict";
import * as X from "./math.js";
const upto = (n) => Array.from({ length: n }, (_, i) => i + 1);
const left = upto(200).filter(X.passes);
assert.deepEqual(left, [12, 24, 30, 36, 48, 56, 60, 72, 80, 90, 96, 105, 108, 112, 120, 132, 144, 150, 160, 168, 180, 192]);
for (const y of [2026, 2028, 2030, 1000]) assert(!X.passes(y));
assert(X.factor(2027).length === 1 && X.factor(2029).length === 1);
assert.deepEqual(X.survivors(1e6, [200, 1000, 1e4, 1e5, 1e6]), [22, 92, 569, 3275, 18461]);
assert.equal(upto(1000).filter(X.passes).length, 92);
// every one of the later reasons, and what is left
const R = X.reasons, by = (k) => left.filter(R[k]);
assert.deepEqual(by("half"), [30, 90, 150]);
assert.deepEqual(by("room"), [12, 30, 56, 80, 105, 132]);
assert.deepEqual(by("few"), [12, 24, 36, 48, 72, 80, 96, 108, 112, 150, 160, 192]);
assert.deepEqual(left.filter((n) => !Object.values(R).some((f) => f(n))), [60, 144, 168, 180]);
for (const n of [300, 600, 1050, 3000]) assert(R.half(n) || R.six(n) || !X.passes(n));
// numbers of elements
assert(15 * 6 + 21 * 4 === 174 && 12 * 10 + 8 === 128 && 1 + 24 + 20 + 15 === 60);
for (const [p, q, r] of [[2, 3, 5], [3, 5, 7], [7, 11, 13]]) assert.equal(p * q * (r - 1) + r * (q - 1) + q * (p - 1) + 1, p * q * r + (r - 1) * (q - 1));
// the two groups with 20160 elements: count L by brute force over its tables, up to multiples
const sum = (o) => Object.values(o).reduce((a, b) => a + b);
assert(sum(X.ordersA) === 20160 && sum(X.ordersL) === 20160 && X.ordersA[15] === 2688 && X.ordersA[6] > 0);
{
  const mul = (a, b) => { let r = 0; for (let i = 0; i < 2; i++) if ((b >> i) & 1) r ^= a << i; return r & 4 ? r ^ 7 : r; };
  const M = Array.from({ length: 16 }, (_, i) => mul(i >> 2, i & 3)), m = (a, b) => M[(a << 2) | b], seen = {};
  const times = (A, B) => { const C = []; for (let i = 0; i < 3; i++) for (let j = 0; j < 3; j++) C.push(m(A[3 * i], B[j]) ^ m(A[3 * i + 1], B[3 + j]) ^ m(A[3 * i + 2], B[6 + j])); return C; };
  const scalar = (A) => !(A[1] | A[2] | A[3] | A[5] | A[6] | A[7]) && A[0] === A[4] && A[4] === A[8];
  for (let c = 0; c < 4 ** 9; c++) {
    const A = Array.from({ length: 9 }, (_, i) => (c >> (2 * i)) & 3), [a, b, d, e, f, g, h, i, j] = A;
    if ((m(a, m(f, j) ^ m(g, i)) ^ m(b, m(e, j) ^ m(g, h)) ^ m(d, m(e, i) ^ m(f, h))) !== 1) continue;
    let P = A, o = 1;
    while (!scalar(P)) (P = times(P, A)), o++;
    seen[o] = (seen[o] ?? 0) + 1 / 3;
  }
  for (const o in seen) assert.equal(Math.round(seen[o]), X.ordersL[o]);
  assert.equal(Object.keys(seen).length, 6);
}
// the middles in the group of five things
let one = 0, two = 0;
const key = String, per = {};
for (const u of X.ones) for (const v of X.twos) {
  const { order, z } = X.middle(u, v);
  assert.equal(order % 2, 0);
  assert(key(X.after(z, z)) === "0,1,2,3,4" && key(X.after(z, u)) === key(X.after(u, z)) && key(X.after(z, v)) === key(X.after(v, z)));
  X.moved(z) === 2 ? one++ : two++;
  per[key(z)] = (per[key(z)] ?? 0) + 1;
}
assert(X.ones.length === 10 && X.twos.length === 15 && one === 90 && two === 60);
for (const z of X.ones) assert.equal(per[key(z)], 9);
for (const z of X.twos) assert.equal(per[key(z)], 4);
assert.equal(9 * 8 + 4 * 12, 120);
// the estimate of the scarce sizes
for (const u of [0.1, 0.3, 0.5, 0.6]) assert(1 / (1 - u) <= Math.exp(2 * u));
for (const y of [1, 1.5, 2, 7.9, 50]) { let s = 0, t = 0; for (let k = Math.floor(y) + 1; k < 1e5; k++) s += 1 / k / k; for (let k = 1; k <= y; k++) t += k ** -0.75; assert(s < 2 / y && t <= 4 * y ** 0.25); }
// sizes of classes, perfect numbers, squares, draws
for (const [n, c] of [[60, [15, 20, 12, 12]], [168, [21, 56, 42, 24, 24]]]) for (let m = 1; m < 2 ** c.length - 1; m++) assert(n % (1 + c.reduce((s, k, i) => s + ((m >> i) & 1) * k, 0)));
for (const k of [2, 3, 5, 7, 13]) assert(!X.passes(2 ** (k - 1) * (2 ** k - 1)));
assert.deepEqual(upto(240).filter((p) => X.factor(p).length === 1 && X.factor(p)[0][1] === 1 && Number.isInteger(Math.sqrt((p * p + 1) / 2))), [7, 41, 239]);
assert(7 ** 4 * 48 * 2400 / 2 === 11760 ** 2 && X.ordersA[6] === 5040 && 12432 * 60 === 37 * 20160 && Math.abs((37 / 60) ** 10 - 0.008) < 1e-4);
console.log("no-simple-order: all right");
