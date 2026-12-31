// Tests by numbers of what the text and the pieces of "Arithmetic for few" say.
import assert from "node:assert/strict";
import * as X from "./math.js";
const range = (n) => Array.from({ length: n }, (_, i) => i), same = (a, b, m) => assert.deepEqual(a, b, m);

// all tables for four signs: exactly one way of filling them obeys
{
  let good = [];
  const row = (n) => range(4 ** n).map((c) => range(n).map((i) => Math.floor(c / 4 ** i) % 4));
  for (const s of row(6)) {
    const sum = Object.fromEntries(X.sumCells.map((c, i) => [c, s[i]]));
    if (range(4).some((x) => new Set(range(4).map((y) => X.plus({ sum }, x, y))).size < 4)) continue;
    for (const m of row(3)) { const t = { sum, product: Object.fromEntries(X.productCells.map((c, i) => [c, m[i]])) }; if (!X.broken(t)) good.push(t); }
  }
  assert.equal(good.length, 1);
  same(good[0], { sum: { 11: 0, 12: 3, 13: 2, 22: 0, 23: 1, 33: 0 }, product: { 22: 3, 23: 1, 33: 2 } });
  assert(X.broken(X.clock()).words.includes("divide"));
}
// the worlds are fields, and their first number visits all the others
for (const w of Object.values(X.W)) {
  assert.equal(w.powers.length, w.q - 1), assert.equal(new Set(w.powers).size, w.q - 1);
  const some = w.q > 30 ? range(20).map(() => Math.floor(Math.random() * w.q)) : range(w.q);
  for (const x of some) for (const y of some) for (const z of some.slice(0, 9)) assert.equal(w.mul(x, w.add(y, z)), w.add(w.mul(x, y), w.mul(x, z)));
  // one more: what is said of the list Z
  const m = w.q - 1, silent = range(m).filter((k) => X.onemore(w, k) === undefined);
  same(silent, [w.p === 2 ? 0 : m / 2]);
  for (const k of range(m)) if (!silent.includes(k)) {
    assert.equal(X.onemore(w, -k), X.mod(X.onemore(w, k) - k, m)), assert.equal(X.onemore(w, w.p * k), (w.p * X.onemore(w, k)) % m);
    for (const i of range(m).slice(0, 9)) assert.equal(w.add(w.powers[i], w.powers[(i + k) % m]), w.powers[(i + X.onemore(w, k)) % m]);
  }
  // products, powers, sums of powers
  assert.equal(w.powers.reduce((a, b) => w.mul(a, b)), w.p === 2 ? 1 : w.powers[m / 2]);
  const minus = w.p === 2 ? 1 : w.powers[m / 2];
  for (let k = 1; k <= 2 * m; k++) assert.equal(range(m).reduce((s, i) => w.add(s, w.powers[(i * k) % m]), 0), k % m ? 0 : minus);
}
same(range(8).map((k) => X.onemore(X.W[9], k)), [4, 2, 7, 6, undefined, 3, 5, 1]);
same(range(7).map((k) => X.onemore(X.W[8], k)), [undefined, 3, 6, 1, 5, 4, 2]);
same(X.W[13].powers, [1, 2, 4, 8, 3, 6, 12, 11, 9, 5, 10, 7]);
same(range(12).filter((g) => g && new Set(range(12).map((k) => Number(BigInt(g) ** BigInt(k) % 13n))).size === 12), [2, 6, 7, 11]);

// the sieve and the account
same([1, 2, 3, 4, 5].map((d) => X.polynomials(d).filter(X.irreducible).length), [2, 1, 2, 3, 6]);
for (let d = 1; d < 11; d++) assert.equal(X.polynomials(d).filter(X.irreducible).length, X.count(2, d));
assert.equal(X.count(2, 6), 9);
for (const q of [2, 3, 4, 5, 7, 8, 9]) for (let n = 1; n < 12; n++) assert(Number.isInteger(X.count(q, n)) && X.count(q, n) >= 1);
{
  const pressed = [];
  for (const d of range(5)) for (const f of X.polynomials(d + 1)) if (!X.crossed(pressed, f)) assert(X.irreducible(f)), pressed.push(f);
  assert.equal(pressed.length, 14);
}
// rulers
const perfect = (l, N) => X.distances(l, N).slice(1).every((n) => n === 1);
same(X.singer(X.W[8]), [0, 1, 3]), same(X.singer(X.W[27]).length, 4);
assert(perfect(X.singer(X.W[27]), 13));
assert.throws(() => X.singer(X.W[64]));
{
  // the rule modulo 3 gives the lamps on thirteen seats
  const u = [0, 0, 1];
  while (u.length < 13) u.push((u.at(-2) + 2 * u.at(-3)) % 3);
  same(u, [0, 0, 1, 0, 1, 2, 1, 1, 2, 0, 1, 1, 1]);
  same(range(13).filter((k) => !u[k]), [0, 1, 3, 9]), same(X.singer(X.W[27]), [0, 1, 3, 9]);
  // g^9 = g + 1, g^13 = 2, and the first three coefficients c2, c1, c0 + c2 that the text reads off
  const w = X.W[27], c = w.powers.map((x) => w.list(x));
  same(c[9], [1, 1, 0]), same(c[13], [2, 0, 0]);
  for (const k of range(26)) same([0, 1, 2].map((j) => c[(k + j) % 26][2]), [c[k][2], c[k][1], (c[k][0] + c[k][2]) % 3]);
}
const D125 = X.singer(X.world(5, [2, 2, 0], 5).powers.length === 124 ? X.world(5, [2, 2, 0], 5) : X.world(5, [2, 3, 0], 5));
assert(D125.length === 6 && perfect(D125, 31));
for (const [l, N, L] of [[[0, 1, 3, 9], 13, 7], [[0, 1, 4, 14, 16], 21, 11], [[5, 6, 8, 13, 17, 23], 31, 18]]) {
  assert(perfect(l, N));
  const gaps = l.map((x, i) => X.mod(l[(i + 1) % l.length] - x, N));
  assert.equal(N - Math.max(...gaps), L);
}
for (const l of [[0, 4, 5, 7], [0, 2, 7, 8, 11], [0, 1, 3, 8, 12, 18], [0, 1, 4, 6]]) { const d = l.flatMap((a) => l.filter((b) => b > a).map((b) => b - a)); assert.equal(new Set(d).size, d.length); }
{
  // the shortest straight rulers with 4, 5 and 6 marks, by trying all
  const best = (k) => { for (let L = 1; ; L++) { const go = (l, used) => { if (l.length === k) return l.at(-1) === L; for (let x = l.at(-1) + 1; x <= L; x++) { const d = l.map((y) => x - y); if (!d.some((e) => used.has(e)) && go([...l, x], new Set([...used, ...d]))) return true; } return false; }; if (go([0], new Set())) return L; } };
  same([4, 5, 6].map(best), [6, 11, 17]);
}
// signals
same(X.signals.map((s) => X.worst(s.h)).filter((_, i) => i !== 1), [11, 1]);
assert(X.worst(X.signals[1].h) > 1 && new Set(X.signals[1].h).size === 12);
for (const p of [5, 7, 11, 13, 17]) for (let g = 2; g < p; g++) { const h = range(p - 1).map((i) => Number(BigInt(g) ** BigInt(i + 1) % BigInt(p))); if (new Set(h).size === p - 1) assert(X.worst(h) <= 1); }
for (const w of Object.values(X.W)) for (let r = 1; r < Math.min(w.q, 30); r++) if (X.gcd(r, w.q - 1) === 1) { const h = X.walkers(w, r); assert(new Set(h).size === w.q - 2 && !h.includes(undefined) && X.worst(h) <= 1); }
// Fibonacci
same(X.fibonacci(7), [0, 1, 1, 2, 3, 5, 1, 6, 0, 6, 6, 5, 4, 2, 6, 1]);
same([7, 13, 17, 23, 11, 19, 31, 41, 29, 47].map((p) => X.fibonacci(p).length), [16, 28, 36, 48, 10, 18, 30, 40, 14, 32]);
for (const p of X.primes) if (p !== 2 && p !== 5) assert.equal((X.hasroot(p) ? p - 1 : 2 * (p + 1)) % X.fibonacci(p).length, 0), assert.equal(X.hasroot(p), [1, 9].includes(p % 10));
// jumps
for (const w of Object.values(X.W)) {
  const rings = range(w.q - 1).map((k) => X.ring(w, k).length);
  assert(rings.every((d) => w.n % d === 0));
  for (let d = 1; d <= w.n; d++) if (w.n % d === 0) {
    const S = [0, ...X.inside(w, d).map((k) => w.powers[k])];
    assert.equal(S.length, w.p ** d);
    for (const x of S) for (const y of S) assert(S.includes(w.add(x, y)) && S.includes(w.mul(x, y)));
  }
}
assert.equal(range(63).filter((k) => X.ring(X.W[64], k).length === 6).length, 54);
// seven equal parts, the sum of two squares, the half in characteristic two
same([2, 3, 13, 29].map((p) => range(7).slice(1).find((d) => p ** d % 7 === 1)), [3, 6, 2, 1]);
same(range(7).filter((r) => r && range(7).slice(1).find((d) => r ** d % 7 === 1) === 6), [3, 5]);
for (const w of [X.W[8], X.W[16], X.W[64]]) {
  const T = (c) => { let s = 0, x = c; for (let i = 0; i < w.n; i++) (s = w.add(s, x)), (x = w.mul(x, x)); return s; };
  const values = new Set(range(w.q).map((x) => w.add(w.mul(x, x), x)));
  assert(values.size === w.q / 2 && range(w.q).every((c) => values.has(c) === (T(c) === 0)));
}
for (const w of [X.W[9], X.W[25], X.W[27], X.W[7]]) assert(range(w.q).some((a) => range(w.q).some((b) => w.add(w.mul(a, a), w.mul(b, b)) === w.powers[(w.q - 1) / 2])));
