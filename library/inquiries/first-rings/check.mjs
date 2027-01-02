// By numbers: what the pieces and the text say.
import assert from "node:assert/strict";
import * as X from "./math.js";
const same = assert.deepEqual, near = (a, b, e) => assert(Math.abs(a - b) <= e, `${a} is not near ${b}`);
const all = (n, k) => Array.from({ length: k ** n }, (_, v) => Array.from({ length: n }, (_, i) => Math.floor(v / k ** i) % k));
const zero = (a) => a.every((v) => v === 0), key = (a) => a.join();

// the game: ends for powers of two, and only for these
for (const n of [2, 4]) for (const a of all(n, n === 2 ? 40 : 9)) { let b = a, k = 0; while (!zero(b)) (b = X.step(b)), assert(++k < 60); }
for (let i = 0; i < 300; i++) { let b = Array.from({ length: 8 }, () => Math.floor(Math.random() * 1000)), k = 0; while (!zero(b)) (b = X.step(b)), assert(++k < 200); }
for (const n of [3, 5, 6, 7, 9, 10, 11, 12]) {
  const m = n % 2 ? n : n % 4 ? n / 2 : n / 4;
  let b = Array.from({ length: n }, (_, i) => +(i % m < 2)), seen = new Set();
  while (!seen.has(key(b))) assert(!zero(b)), seen.add(key(b)), (b = X.step(b));
}
{ let b = [1, 0, 0]; for (let i = 0; i < 9; i++) (b = X.step(b)), assert.equal(b.reduce((s, v) => s + v), 2); }

// polynomials in x with 1 + 1 = 0 on a circle with n places
const one = (n, ...e) => { const a = Array(n).fill(0); for (const k of e) a[k % n] ^= 1; return a; };
const times = (a, b) => { const n = a.length, c = Array(n).fill(0); a.forEach((v, i) => b.forEach((w, j) => (c[(i + j) % n] ^= v & w))); return c; };
const power = (a, k) => (k ? times(a, power(a, k - 1)) : one(a.length, 0));
for (const a of all(5, 2)) same(X.step(a), times(one(5, 0, 1), a));
assert(zero(power(one(4, 0, 1), 4)) && !zero(power(one(4, 0, 1), 3)) && zero(power(one(8, 0, 1), 8)));
same(power(one(4, 0, 1), 3), [1, 1, 1, 1]);
for (const [n, back] of [[5, 15], [7, 7]]) for (const a of all(n, 2)) {
  const from = all(n, 2).filter((b) => key(X.step(b)) === key(a)).length, even = a.reduce((s, v) => s + v) % 2 === 0;
  assert.equal(from, even ? 2 : 0);
  if (even) { let b = a; for (let i = 0; i < back; i++) b = X.step(b); same(b, a); }
}
{ const a = one(8, 0, 1, 3); same(power(a, 4), one(8, 0)); same(power(a, 3), one(8, 0, 2, 5, 6, 7)); }
for (const a of all(8, 2)) same(power(a, 8), a.reduce((s, v) => s + v) % 2 ? one(8, 0) : Array(8).fill(0));

// clocks
for (let m = 2; m <= 16; m++) for (let a = 0; a < m; a++) { const o = X.timesTable(m, a); assert.equal(o.filter((v) => !v).length * new Set(o).size, m); }
same([1, 5, 7, 11].map((a) => X.clockSays(12, a).endsWith("nothing.")), [true, true, true, true]);
assert.equal([...Array(12).keys()].filter((a) => X.clockSays(12, a).endsWith("nothing.")).length, 4);

// rows without end
for (const [rule] of X.RULES) {
  const d = Math.max(...rule), row = new Map([[0, 1], [2, 1], [3, 1], [7, 1]]), seen = new Set();
  for (const free of all(d, 2)) {
    const b = X.past(rule, row, free, -30, 30);
    for (let k = -30 + d; k <= 30; k++) assert.equal(rule.reduce((s, e) => s ^ b.get(k - e), 0), row.get(k) ?? 0);
    seen.add(key([...b.values()]));
  }
  assert.equal(seen.size, 2 ** d);
}
same(all(2, 2).filter((f) => X.short([0, 1, 2], new Map([[0, 1], [3, 1]]), f)), [[1, 1]]);
same(all(1, 2).filter((f) => X.short([0, 1], new Map([[0, 1]]), f)), []);
same(all(1, 2).filter((f) => X.short([0, 1], new Map(), f)), [[0]]);
// Life: the two blocks, and the count of the squares
{
  const life = (on, x, y) => { let c = 0; for (const i of [-1, 0, 1]) for (const j of [-1, 0, 1]) if ((i || j) && on(x + i, y + j)) c++; return c === 3 || (c === 2 && on(x, y)); };
  for (let r = 0; r < 200; r++) {
    const g = new Map(), at = (mid) => (x, y) => (Math.abs(x) <= 2 && Math.abs(y) <= 2 ? mid && !x && !y : (g.has(`${x},${y}`) || g.set(`${x},${y}`, Math.random() < 0.4), g.get(`${x},${y}`)));
    for (let x = -4; x <= 4; x++) for (let y = -4; y <= 4; y++) assert.equal(life(at(true), x, y), life(at(false), x, y));
  }
  const n = 5e8;
  assert(n * n * Math.log2(1 - 2 ** -25) < -20 * n + 4);
}

// differences
same(X.differences([0, 1, 5, 14, 30, 55], 4), [[0, 1, 5, 14, 30, 55], [1, 4, 9, 16, 25], [3, 5, 7, 9], [2, 2, 2], [0, 0]]);
for (const { c, at, by } of X.TABLES) {
  const row = X.cubic(c, 10);
  assert(zero(X.differences(row, 4)[4]));
  row[at] += by;
  const last = X.differences(row, 4)[4], big = last.map(Math.abs);
  assert.equal(big.indexOf(Math.max(...big)), at - 2), assert.equal(last[at - 2], 6 * by);
  assert.equal(new Set([row[at], ...X.cubic(c, 10)]).size >= 2, true);
}
const choose = (k, j) => { let c = 1; for (let i = 0; i < j; i++) c = (c * (k - i)) / (i + 1); return c; };
for (let n = 0; n < 60; n++) {
  let squares = 0, fourth = 0, sq = 0;
  for (let k = 1; k <= n; k++) squares += k * k;
  for (let k = 0; k < n; k++) (fourth += k ** 4), (sq += k * k);
  assert.equal(choose(n, 1) + 3 * choose(n, 2) + 2 * choose(n, 3), squares), assert.equal((n * (n + 1) * (2 * n + 1)) / 6, squares);
  near(n ** 5 / 5 - n ** 4 / 2 + n ** 3 / 3 - n / 30, fourth, 1e-4), near(n ** 3 / 3 - n * n / 2 + n / 6, sq, 1e-6);
  const f = (x) => (x * x - x) / 2;
  assert.equal(f(n) + f(n + 1), n * n);
}
assert.equal(100 - 81 + 64 - 49 + 36 - 25 + 16 - 9 + 4 - 1, 55);
{ let s = 0n; for (let k = 1n; k <= 1000n; k++) s += k ** 10n; assert.equal(s, 91409924241424243424241924242500n); }
// the inverse of (e^D - 1)/D
{ const a = [1, 1 / 2, 1 / 6, 1 / 24, 1 / 120], b = [1]; for (let k = 1; k < 5; k++) b[k] = -a.slice(1, k + 1).reduce((s, v, i) => s + v * b[k - 1 - i], 0); [1, -1 / 2, 1 / 12, 0, -1 / 720].forEach((v, i) => near(b[i], v, 1e-12)); }
for (const x of [-2, 0.5, 3]) near(x ** 3 - 3 * x * x + 6 * x - 6 + (3 * x * x - 6 * x + 6), x ** 3, 1e-9);

// D and x
const sorted = (w) => { let s = new Map([[w, 1]]), k = 0; for (;;) { const now = [...s.keys()].find((v) => X.places(v).length); if (now === undefined) return s; const p = X.places(now); s = X.rewrite(s, now, p[k++ % p.length]); } };
const numbers = (w) => Object.fromEntries(sorted(w));
same(numbers("DDxx"), { xxDD: 1, xD: 4, "": 2 });
same([1, 2, 3, 4].map((n) => Object.values(numbers("xD".repeat(n)))), [[1], [1, 1], [1, 3, 1], [1, 6, 7, 1]]);
for (const w of ["DDDxxx", "xDxDxD", "DxxDDx"]) {
  const act = (word, p) => [...word].reverse().reduce((q, c) => (c === "x" ? [0, ...q] : q.slice(1).map((v, i) => v * (i + 1))), p), out = Array(12).fill(0);
  for (const [v, n] of sorted(w)) act(v, [3, 1, 4, 1, 5]).forEach((c, i) => (out[i] += n * c));
  const want = act(w, [3, 1, 4, 1, 5]);
  same(out.map((v, i) => v - (want[i] ?? 0)), Array(12).fill(0));
}
const mul = (A, B) => A.map((r) => B[0].map((_, j) => r.reduce((s, v, k) => s + v * B[k][j], 0)));
for (const p of [2, 3, 5, 7]) {
  const id = (f) => Array.from({ length: p }, (_, i) => Array.from({ length: p }, (_, j) => f(i, j))), D = id((i, j) => (j === i + 1 ? j : 0)), M = id((i, j) => +(i === j + 1)), A = mul(D, M), B = mul(M, D);
  same(id((i, j) => (A[i][j] - B[i][j] + p) % p), id((i, j) => +(i === j)));
}

// triples
for (const P of X.PRODUCTS) {
  assert(X.det(P.u) !== 0 && X.det(P.w) !== 0);
  near(X.det(X.plus(P, P.flat)), 0, 1e-12);
  let k = 0;
  for (let i = -40; i <= 40; i++) if (X.volume(P, i / 20) === 0) k++, near(i / 20, P.flat, 1e-9);
  assert.equal(k, 1);
  const c = X.corners(P, P.flat), [a, b] = [c[1], c[2]].map((v) => v.map((q, i) => q - c[0][i]));
  near(a[0] * b[1] - a[1] * b[0], 0, 1e-9);
}
{ let q = 1.8; for (let i = 0; i < 50; i++) q -= (q ** 3 - q * q - q - 1) / (3 * q * q - 2 * q - 1); near(q, 1.8395, 0.0005); const a = [1, q, q * q, q ** 3], b = X.step(a); [1, 2, 3, 0].forEach((j, i) => near(b[j], (q - 1) * a[i], 1e-9)); }
{ const pow = [[1, 0, 0]]; for (let i = 0; i < 7; i++) { const [a, b, c] = pow.at(-1); pow.push([c, a ^ c, b]); } same(pow.slice(3), [[1, 1, 0], [0, 1, 1], [1, 1, 1], [1, 0, 1], [1, 0, 0]]); }
{ const odd = (n) => Array.from({ length: n + 1 }, (_, k) => (k & (n - k)) === 0).filter(Boolean).length; assert.equal(odd(100), 8); }
