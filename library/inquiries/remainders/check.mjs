// By numbers: what the pieces and the text say.
import assert from "node:assert/strict";
import * as X from "./math.js";
const range = (n) => Array.from({ length: n }, (_, i) => i);
const mod = X.mod;
const N = (p, k) => X.points(p, k).length;

// eleven more than a cube: nothing up to 100 000, the near misses, and seventeen
{
  let miss = {};
  for (let x = X.least(11); x <= 100000; x++) {
    const [, d] = X.nextSquare(x ** 3 + 11);
    assert.notEqual(d, 0);
    if (x > 10 && Math.abs(d) <= 3) miss[x] = d;
  }
  assert.deepEqual(miss, { 13: 1, 40: -2, 46: -3 });
  assert.equal(X.least(11), -2);
  const hits = [];
  for (let x = X.least(17); x < 20000; x++) if (X.nextSquare(x ** 3 + 17)[1] === 0) hits.push(x);
  assert.deepEqual(hits, [-2, -1, 2, 4, 8, 43, 52, 5234]);
  assert(Math.abs(1 / Math.sqrt(1e5) - 0.003) < 2e-4);
  for (let x = -40; x < 40; x++) for (const k of [11, 17, -5]) assert(!/NaN|undefined/.test(X.huntWords(k, x)));
  assert.deepEqual(X.close(11, -9, 100000), { hits: [], near: [-2, -1, 0, 1, 2, 3, 6, 13, 40, 46] });
  assert.equal(47 ** 2, 2209);
  assert.deepEqual(X.close(17, -9, 100000).hits, hits);
}
// the numbers of the hunt and of the divisors stay exact up to the limit
for (const x of [X.LIMIT, X.LIMIT - 1, X.LIMIT - 7]) for (const k of [11, 17]) {
  const v = BigInt(x) ** 3n + BigInt(k), [r, d] = X.nextSquare(x ** 3 + k);
  assert.equal(BigInt(x ** 3 + k), v);
  assert.equal(BigInt(r) ** 2n - v, BigInt(d));
}
assert(Number.isSafeInteger(X.LIMIT ** 3 + 17) && Number.isSafeInteger(X.LIMIT ** 2 + 16));
// 2028
for (const [n, s, m] of [[2, 2, 9], [3, 2, 9], [5, 3, 11], [4, 11, 16], [6, 4, 7]]) assert(!X.sums(n, s, m).has(2028 % m));
assert.deepEqual([...X.sums(2, 2, 9)].sort((a, b) => a - b), [0, 1, 2, 4, 5, 7, 8]);
assert(X.sums(2, 2, 3).has(0));
for (const n of [2, 3, 4, 5, 6]) for (let m = 2; m < 20; m++) assert(!/NaN|undefined/.test(X.clockWords(n, 3, m)));
for (const p of [7, 13]) assert.equal(X.sums(5, 1, p).size, p);
for (const p of X.primes(60)) for (const n of [2, 3, 4, 5, 6]) if ((p - 1) % n === 0) assert(X.sums(n, 1, p).size <= (p - 1) / n + 1);
// the book: every single mistake and every exchange
{
  assert.equal(X.check(X.good) % 11, 0);
  let blind = 0;
  for (const i of range(10)) for (const t of range(i === 9 ? 11 : 10)) {
    if (t === X.good[i]) continue;
    const d = [...X.good];
    d[i] = t;
    assert(X.check(d) % 11);
    if (X.check(d) % 10 === X.check(X.good) % 10) blind++;
  }
  assert(blind > 0);
  for (const i of range(10)) for (const j of range(i)) {
    const d = [...X.good];
    [d[i], d[j]] = [d[j], d[i]];
    assert.equal(X.check(d) % 11 === 0, d[i] === d[j]);
  }
  assert.equal(mod(1 * 1 + 3 * 6 - (1 * 6 + 3 * 1), 10), 0);
}
// the table, and every clock for every k
for (const [m, x, y] of [[7, 0, 2], [9, 2, 1], [13, 1, 5]]) assert.equal(mod(y * y - x ** 3 - 11, m), 0);
for (let m = 2; m < 14; m++) assert([0, 1, 2].some((x) => range(m).some((y) => mod(y * y - x ** 3 - 11, m) === 0)));
for (let m = 1; m < 200; m++) {
  const S = new Set(range(m).map((y) => (y * y) % m)), C = [...new Set(range(m).map((x) => (((x * x) % m) * x) % m))];
  for (const k of range(m)) assert(C.some((c) => S.has((c + k) % m)));
}
// climbing
for (const [a, p] of [[11, 5], [11, 7], [12, 13], [2, 7]]) {
  let y = X.start(a, p);
  for (let e = 1; p ** (e + 1) < 3e7; e++) {
    const fit = X.step(a, p, e, y).filter((c) => c.rest === 0);
    assert.equal(fit.length, 1);
    assert.equal(mod(a - fit[0].y ** 2, p ** (e + 1)), 0);
    y = fit[0].y;
  }
}
assert.match(X.stepWords(12, 13, 1, X.step(12, 13, 1, 5).find((c) => c.y === 5)), /12 - 5\^2\$ is \$156\$/);
for (const p of X.primes(60)) if ((p - 1) % 5) assert.equal(X.sums(5, 1, p).size, p);
for (const p of [2, 3, ...X.primes(40)]) assert.equal(N(p, 0), p);
// sums of powers
for (const p of [3, 5, 7, 11, 13]) for (let j = 1; j < 30; j++) assert.equal(range(p).reduce((s, x) => (s + X.powmod(x, j, p)) % p, 0), j % (p - 1) ? 0 : p - 1);
// for p = 13 the remainder and the size leave two numbers
assert(mod(-15 * 16, 13) === 7 && [7, 20].every((n) => Math.abs(n - 13) < 2 * Math.sqrt(13)));
// the count, its remainder, six classes
for (const p of X.primes(80).slice(2)) for (const k of range(p)) {
  const n = N(p, k);
  if (p % 3 === 2) assert.equal(n, p);
  else {
    const r = mod(-Number(X.binom((p - 1) / 2, (p - 1) / 3) % BigInt(p)) * X.powmod(k, (p - 1) / 6, p), p);
    assert.equal(n % p, r);
    if (k) assert(n % p && [0, 2, 3, 5].includes(n % 6));
  }
  if (k) assert(Math.abs(n - p) <= 2 * Math.sqrt(p));
}
assert.deepEqual([7, 13, 19, 31].map((p) => N(p, 11 % p)), [2, 18, 11, 24]);
assert.deepEqual(range(7).map((k) => N(7, k)), [7, 11, 8, 12, 2, 6, 3]);
assert.equal(X.binom(15, 10), 3003n);
assert.equal(11 ** 5, 161051);
assert.equal(mod(-3003 * 161051, 31), 24);
assert.equal(X.binom(18, 12), 18564n);
assert.equal(37 * 501 + 27, 18564);
assert.equal(N(37, 1), 47);
assert(47 % 37 === 10 && 2 * Math.sqrt(37) < 12.2 && 2 * Math.sqrt(31) < 12);
for (const p of [7, 13]) for (const k of range(p)) for (let c = 1; c < p; c++) assert.equal(N(p, k), N(p, (k * X.powmod(c, 6, p)) % p));
// primes that divide y² + 1, and those that bring the contradiction
{
  const seen = new Set(range(100).flatMap((i) => X.factors((i + 1) ** 2 + 1)));
  for (const p of seen) assert(p === 2 || p % 4 === 1);
  for (const p of [5, 13, 17, 29, 37]) assert(seen.has(p));
  for (const [x, q] of [[5, 19], [9, 7], [13, 139]]) assert(X.factors(x * x - 3 * x + 9).includes(q) && q % 4 === 3);
  for (let x = -399; x < 400; x += 4) assert(X.factors(x * x - 3 * x + 9).some((q) => q % 4 === 3 && [...range(q)].every((y) => (y * y + 16) % q)));
}
assert.equal(15 ** 3 - 11, 58 ** 2);
for (let x = -20; x < 20; x++) if (mod(x, 4) !== 1) for (let y = 0; y < 4; y++) assert(mod(y * y - x ** 3 - 11, 4));
// the family: k = M³ - N²
{
  const fine = (n) => X.factors(Math.abs(n)).every((q) => q % 4 !== 3), ks = new Set();
  for (let M = -9; M < 12; M += 4) for (let n = 2; n < 30; n += 2) if (fine(n)) ks.add(M ** 3 - n * n);
  for (const k of [11, 23, -73, -5, -17, -65, 339]) assert(ks.has(k), `${k}`);
  for (const k of ks) {
    assert.equal(mod(k, 4), 3);
    for (let x = X.least(k); x < 3000; x++) assert(X.nextSquare(x ** 3 + k)[1] !== 0, `${k} ${x}`);
  }
  for (let x = X.least(-6); x < 20000; x++) assert(X.nextSquare(x ** 3 - 6)[1] !== 0);
}
// the plane: eight points can avoid it, nine cannot; the congruences of the proof for p = 3 and 5
{
  const all = range(9).map((i) => [i % 3, Math.floor(i / 3)]);
  assert.equal(X.three([[0, 0], [0, 0], [1, 0], [1, 0], [0, 1], [0, 1], [1, 1], [1, 1]]), null);
  const go = (P, i) => (X.three(P) ? true : P.length === 9 ? false : range(9 - i).every((j) => go([...P, all[i + j]], i + j)));
  assert(go([], 0));
  let seed = 5;
  const rnd = (n) => (seed = (seed * 48271) % 2147483647) % n;
  const tally = (P, p) => {
    let T = new Map([["0,0,0", 1n]]);
    for (const [a, b] of P) {
      const U = new Map(T);
      for (const [key, c] of T) {
        const [n, u, v] = key.split(",").map(Number), to = [n + 1, (u + a) % p, (v + b) % p].join();
        U.set(to, (U.get(to) ?? 0n) + c);
      }
      T = U;
    }
    return (j) => T.get(`${j},0,0`) ?? 0n;
  };
  assert.equal(X.choices(range(9).map(() => [0, 0]), 3)[3], 84);
  for (let round = 0; round < 500; round++) {
    const P = range(9).map(() => [rnd(3), rnd(3)]), f = tally(P, 3), c = X.choices(P, 3);
    for (const j of range(10)) assert.equal(BigInt(c[j]), f(j));
    const w = X.tallyWords(P).match(/= (-?\d+)\$/g).map((s) => parseInt(s.slice(2)));
    assert(w.length === 3 && w.every((n) => n % 3 === 0));
  }
  for (const p of [3, 5]) for (let round = 0; round < 40; round++) {
    const P = range(4 * p - 3).map(() => [rnd(p), rnd(p)]), z = (n) => assert.equal(((n % BigInt(p)) + BigInt(p)) % BigInt(p), 0n);
    const f = tally(P, p);
    z(1n - f(p) + f(2 * p) - f(3 * p));
    z(f(p - 1) - f(2 * p - 1) + f(3 * p - 1));
    z(3n - 2n * f(p - 1) - 2n * f(p) + f(2 * p - 1) + f(2 * p));
    assert(f(p) > 0n);
    const g = tally(P.slice(0, 3 * p - 3), p), h = tally(P.slice(0, 3 * p - 2), p), i = tally(P.slice(0, 3 * p - 1), p);
    z(1n - g(p - 1) - g(p) + g(2 * p - 1) + g(2 * p));
    z(1n - h(p) + h(2 * p));
    z(1n - i(p) + i(2 * p));
  }
  for (const p of [2, 3, 5, 7]) for (let n = 0; n < 40; n++) assert.equal(X.binom(n, p) % BigInt(p), BigInt(Math.floor(n / p) % p));
}
// Cole, and the telephone
assert.equal(X.cole[0] * X.cole[1], X.mersenne);
assert.equal(String(X.mersenne).length, 21);
{
  const prod = X.primes(59).reduce((s, q) => s * BigInt(q), 1n);
  assert.equal(X.primes(59).length, 17);
  assert.equal(String(prod).length, 22);
  assert(prod / 59n < X.mersenne);
  for (const p of X.primes(59)) assert.equal(X.coleClock(p).left, X.coleClock(p).right);
  for (let n = 0; n <= 17; n++) assert.equal(/They are equal/.test(X.coleWords(n)), n === 17);
  assert(8e6 / 3.7e10 < 1 / 4600 && (3.7e10 / 8e6) ** 3 > 97e9);
}
// your turn
{
  const C = new Set(range(13).map((x) => X.powmod(x, 3, 13))), F = new Set(range(13).map((x) => X.powmod(x, 4, 13)));
  assert.deepEqual([...C].sort((a, b) => a - b), [0, 1, 5, 8, 12]);
  assert.deepEqual([...F].sort((a, b) => a - b), [0, 1, 3, 9]);
  const D = new Set([...C].flatMap((c) => [...F].map((f) => mod(c - f, 13))));
  assert.deepEqual(range(13).filter((k) => !D.has(k)), [6]);
  const P = range(9).map((i) => [i % 3, Math.floor(i / 3), ((i % 3) ** 2 + Math.floor(i / 3) ** 2) % 3]), Q = [...P, ...P];
  for (let i = 0; i < 18; i++) for (let j = 0; j < i; j++) for (let l = 0; l < j; l++) assert([0, 1, 2].some((c) => (Q[i][c] + Q[j][c] + Q[l][c]) % 3));
  assert.equal(5853886516781223n ** 3n - 447884928428402042307918n ** 2n, 1641843n);
  assert.equal(String(5853886516781223n ** 3n).length, 48);
}
console.log("ok");
