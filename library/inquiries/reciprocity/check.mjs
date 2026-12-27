// By numbers: what the pieces and the text say.
import assert from "node:assert/strict";
import * as X from "./math.js";
const odd = X.primes(3, 199), same = assert.deepEqual;
const allowed = (k, last) => X.primes(2, last).filter((p) => X.root(X.values[k].f, p) >= 0);
const by = (list, n) => [...new Set(list.map((p) => p % n))].sort((a, b) => a - b);

// the first pages
same([4, 7, 9, 18].map((x) => X.factors(x * x - 5)), [[11], [2, 2, 11], [2, 2, 19], [11, 29]]);
same(allowed("five", 89), [2, 5, 11, 19, 29, 31, 41, 59, 61, 71, 79, 89]);
same(by(allowed("five", 400).slice(2), 10), [1, 9]);
same(allowed("three", 61), [2, 3, 11, 13, 23, 37, 47, 59, 61]);
same(allowed("two", 47), [2, 7, 17, 23, 31, 41, 47]);
for (const p of odd) {
  if (p !== 5) assert.equal(X.isSquare(5, p), [1, 9].includes(p % 10)), assert.equal(X.isSquare(5, p), X.isSquare(p, 5));
  if (p > 3) assert.equal(X.isSquare(3, p), [1, 11].includes(p % 12));
  assert.equal(X.isSquare(2, p), [1, 7].includes(p % 8));
  assert.equal(X.isSquare(-1, p), p % 4 === 1);
  assert([2, 3, 6].some((a) => X.isSquare(a, p)));
}
// the table, and the pieces agree with it
for (const p of odd) for (const q of odd) if (p !== q) assert.equal(X.isSquare(p, q) === X.isSquare(q, p), !(p % 4 === 3 && q % 4 === 3));

// shuffles: the sign is the square, the power, the three moves, and it multiplies in both entries
for (let n = 1; n < 46; n += 2) for (let a = 1; a < Math.max(n, 2); a++) if (X.gcd(a, n) === 1) {
  const s = X.signOf(X.shuffle(a, n));
  assert.equal(s, X.sign(a, n));
  if (X.isPrime(n)) assert.equal(s > 0, X.isSquare(a, n)), assert.equal(X.mod(s, n), X.power(a, (n - 1) / 2, n));
  assert.equal(s, X.factors(n).reduce((t, p) => t * X.sign(a, p), 1));
  if (X.isSquare(a, n)) assert.equal(s, 1);
}
same([1, 2, 3, 4, 5, 6].map((a) => X.sign(a, 7)), [1, 1, -1, 1, -1, -1]);
same([...Array(10)].map((_, i) => i + 1).filter((a) => X.sign(a, 11) > 0), [1, 3, 4, 5, 9]);
for (let n = 3; n < 60; n += 2) {
  assert.equal(X.crossings(X.shuffle(2, n)).length, (n * n - 1) / 8);
  assert.equal(X.crossings(X.shuffle(-1, n)).length, ((n - 1) * (n - 2)) / 2);
}
assert.equal(X.crossings(X.shuffle(2, 15)).length, 28);

// dealing
for (const [m, n] of [[3, 5], [5, 3], [3, 7], [5, 7], [7, 9], [9, 11], [1, 5]]) {
  const rd = X.move("rows", "diagonal", m, n), cd = X.move("columns", "diagonal", m, n), rc = X.move("rows", "columns", m, n);
  assert(rd.every((q, p) => q % n === p % n) && cd.every((q, p) => Math.floor(q / n) === Math.floor(p / n)));
  assert.equal(X.signOf(rd), X.sign(n, m));
  assert.equal(X.signOf(cd), X.sign(m, n));
  assert.equal(X.crossings(rc).length, (m * (m - 1) * n * (n - 1)) / 4);
  assert.equal(X.signOf(rc), m % 4 === 3 && n % 4 === 3 ? -1 : 1);
  for (let k = 0; k < m * n; k++) assert.equal(X.lay.diagonal(m, n)(k % m, k % n), k);
}

// without factors
assert(X.isPrime(9907) && !X.isSquare(1001, 9907) && X.sign(1001, 9907) === -1 && 9907 % 1001 === 898);
for (let a = 1; a < 40; a++) for (let n = 1; n < 90; n += 2) if (X.gcd(a, n) === 1) {
  assert.equal(X.sign(a, n), X.sign(a, n + 4 * a));
}
assert.equal(X.power(2, 7, 15), 8);
assert.equal(X.power(2, 280, 561), 1);
assert.equal(X.sign(2, 561), 1);
assert.equal(X.power(5, 280, 561), 67);
const passing = (n) => {
  const all = [...Array(n).keys()].filter((a) => X.gcd(a, n) === 1);
  return all.filter((a) => X.power(a, (n - 1) / 2, n) === X.mod(X.sign(a, n), n)).length / all.length;
};
for (let n = 9; n < 1200; n += 2) if (!X.isPrime(n)) assert(passing(n) <= 0.5);
assert.equal(passing(1729), 0.5);
assert(2 ** -20 < 1e-6);

// nobody deceives every prime
const no = (a) => X.primes(3, 1000).find((p) => X.sign(X.mod(a, p), p) < 0);
assert.equal(no(211), 11);
assert.equal(6469693231, 2 * 3 * 5 * 7 * 11 * 13 * 17 * 19 * 23 * 29 + 1);
assert(no(6469693231) > 29);
for (let a = -300; a <= 300; a++) assert.equal(no(a) === undefined, a >= 0 && Number.isInteger(Math.sqrt(a)));
same([X.sign(6, 17), X.sign(6, 65), X.sign(6, 5), X.sign(6, 13)], [-1, -1, 1, -1]);

// polygons
for (const p of [3, 5, 7, 11, 13, 17]) {
  const g = X.total(p, X.turned(p, 1)), r = Math.sqrt(p), e = 1e-9;
  assert(p % 4 === 1 ? Math.abs(g[0] - r) < e && Math.abs(g[1]) < e : Math.abs(g[1] - r) < e && Math.abs(g[0]) < e);
  for (const q of odd) if (q !== p) {
    const star = p % 4 === 1 ? p : -p, t = X.turned(p, q);
    for (let k = 1; k < p; k++) assert.equal(t[k], X.sign(k, p) * X.sign(q, p));
    assert.equal(X.isSquare(star, q), X.isSquare(q, p));
    let N = 1;
    for (let x = 0; x < q; x++) N = X.mod(N * (x * x - star), q);
    assert.equal(N, X.isSquare(q, p) ? 0 : X.mod(-4 * star, q));
  }
}
assert(Math.abs(2 * Math.cos((72 * Math.PI) / 180) - 2 * Math.cos((144 * Math.PI) / 180) - Math.sqrt(5)) < 1e-12);

// cubic polynomials
for (const d of [40, 80, 160]) assert(Math.abs(X.values.nine.f(2 * Math.cos((d * Math.PI) / 180))) < 1e-12);
same(allowed("nine", 73), [3, 17, 19, 37, 53, 71, 73]);
for (const q of odd) if (q > 3) {
  const f = X.values.nine.f, yes = [1, 8].includes(q % 9);
  assert.equal(X.root(f, q) >= 0, yes);
  let N = 1;
  for (let x = 0; x < q; x++) N = X.mod(N * f(x), q);
  assert(yes ? N === 0 : N === 9 % q || N === X.mod(-9, q));
}
for (const p of X.primes(2, 400)) if (p !== 3) {
  let form = false;
  for (let u = 0; u * u < p; u++) for (let v = 1; 27 * v * v <= p; v++) form ||= u * u + 27 * v * v === p;
  assert.equal(X.root(X.values.cube.f, p) >= 0, p % 3 === 2 || form);
}
same(allowed("cube", 157).filter((p) => p % 3 === 1), [31, 43, 109, 127, 157]);
// up to 157 no divisor in the piece sorts the primes that leave 1 for 3
for (const n of [3, 4, 5, 7, 9, 12]) {
  const one = X.primes(5, 157).filter((p) => p % 3 === 1), yes = by(one.filter((p) => X.root(X.values.cube.f, p) >= 0), n), not = by(one.filter((p) => X.root(X.values.cube.f, p) < 0), n);
  assert(yes.some((r) => not.includes(r)), `${n}`);
}

// the problems
for (let y = 2; y < 200; y += 2) {
  const l = X.factors(5 * y * y - 1);
  assert(l.every((q) => [1, 9].includes(q % 10)) && l.some((q) => q % 10 === 9));
}
for (const p of [3, 11, 23, 83]) assert(X.isPrime(p) && X.isPrime(2 * p + 1) && p % 4 === 3 && X.power(2, p, 2 * p + 1) === 1);
const F = [0n, 1n];
for (let k = 2; k < 210; k++) F[k] = F[k - 1] + F[k - 2];
for (const p of odd) if (p !== 5) assert.equal(F[[1, 9].includes(p % 10) ? p - 1 : p + 1] % BigInt(p), 0n);
const run = (p) => { let k = 1; while (X.isSquare(k, p)) k++; return k; };
assert(run(71) === 7 && run(311) === 11);
for (const p of X.primes(3, 2000)) assert(run(p) < 1 + Math.sqrt(p));
same([4, 6, 8, 12, 14, 16].map((x) => x * x - 5), [11, 31, 59, 139, 191, 251]);
assert(Math.abs(1 / (4 * Math.sqrt(Math.E)) - 0.152) < 0.001);
