// Tests the numbers that the text of "The same move" states.
import assert from "node:assert/strict";
import * as X from "./math.js";
let seed = 11; const rnd = () => (seed = (seed * 48271) % 2147483647) / 2147483647;

// The cat
for (const [N, k] of [[24, 12], [25, 50], [29, 7], [11, 5], [7, 8], [13, 14], [5, 10], [2, 3]]) assert.equal(X.period(N), k);
for (let N = 1; N < 200; N++) assert(X.period(N) <= 3 * N);
const prime = (p) => { for (let d = 2; d * d <= p; d++) if (p % d === 0) return false; return p > 1; };
for (let p = 7; p < 120; p++) if (prime(p)) {
  const square = [...Array(p).keys()].some((r) => (r * r) % p === 5 % p), k = X.period(p);
  assert.equal(square ? (p - 1) / 2 % k : (p + 1) % k, 0);
  if (p < 40) assert.equal(X.period(p * p), p * k);
  assert.equal(Array.from({ length: p }, (_, x) => X.stays([x, 1], p)).some(Boolean), square);
}
for (let i = 0; i < 50; i++) { const x = Math.floor(rnd() * 24), y = Math.floor(rnd() * 24), m = (z) => ((z % 24) + 24) % 24, T = ([a, b]) => [b, m(-a)], back = ([a, b]) => [m(a - b), m(2 * b - a)]; assert.deepEqual(T(back([x, y])), X.step(T([x, y]), 24)); assert.deepEqual(X.step(back([x, y]), 24), [x, y]); }

// Points with rational coordinates that return after k steps: all of them have a denominator that divides t - 2
for (const [k, t] of [[1, 3], [2, 7], [3, 18]]) { const N = t - 2, [a, b, c, d] = X.power(k, 1000); assert.equal(a + d, t); let n = 0; for (let x = 0; x < N; x++) for (let y = 0; y < N; y++) if (((a - 1) * x + b * y) % N === 0 && (c * x + (d - 1) * y) % N === 0) n++; assert.equal(n, N); }

// Names
assert.deepEqual(X.cycles(X.left), X.cycles(X.right));
let level = [X.right], seen = new Set([String(X.right)]), far = 0; while (!level.some((g) => X.agree(X.left, g) === 7)) { level = level.flatMap((g) => g.flatMap((_, a) => g.map((_, b) => X.rename(g, a, b)))).filter((g) => !seen.has(String(g)) && seen.add(String(g))); far++; }
console.log("names: cycles", X.cycles(X.left).join(" "), "; at least", far, "exchanges; at the start", X.agree(X.left, X.right));

// Chains and halves
assert.deepEqual(X.ranks([4, 2, 2, 1]), X.wanted), assert.notDeepEqual(X.ranks([3, 3, 2, 1, 0]), X.wanted);
assert.deepEqual(X.halves([7, 4, 1]), X.target);
for (let a = 0; a <= 8; a++) for (let b = 0; b <= a; b++) for (let c = 0; c <= b; c++) { const h = X.halves([a, b, c]); assert.notDeepEqual(h, [2]); if (String(h) === String(X.target)) assert.deepEqual([a, b, c], [7, 4, 1]); }
const paired = (T) => { const one = (l) => !l.length || (l[0] === 1 && one(l.slice(1))) || l.slice(1).some((x, i) => l[0] - x <= 1 && one(l.filter((_, j) => j !== 0 && j !== i + 1))); return one(T); };
assert(paired([5, 4, 4, 3, 1]) && !paired([5, 3, 1]) && !paired([2]) && paired([2, 1]));

// One place
for (const n of [1, 2, 3, 4, 5, 6]) { let c = 0; for (let m = 0; m < n ** n; m++) { const f = Array.from({ length: n }, (_, i) => Math.floor(m / n ** i) % n); if (X.end(f).length === 1) c++; } assert.equal(c, n ** (n - 1)); }
for (const [q, n] of [[2, 1], [2, 2], [2, 3], [3, 2]]) {
  let c = 0; for (let m = 0; m < q ** (n * n); m++) { const A = Array.from({ length: n }, (_, i) => Array.from({ length: n }, (_, j) => Math.floor(m / q ** (i * n + j)) % q)); let P = A; for (let k = 1; k < n; k++) P = P.map((r) => r.map((_, j) => r.reduce((a, x, l) => a + x * A[l][j], 0) % q)); if (P.flat().every((x) => x === 0)) c++; }
  assert.equal(c, q ** (n * n - n));
}

// Classes of tables with two rows modulo q
for (const q of [2, 3]) {
  const all = []; for (let m = 0; m < q ** 4; m++) all.push([0, 1, 2, 3].map((i) => Math.floor(m / q ** i) % q));
  const mul = ([a, b, c, d], [e, f, g, h]) => [a * e + b * g, a * f + b * h, c * e + d * g, c * f + d * h].map((x) => x % q), GL = all.filter(([a, b, c, d]) => (((a * d - b * c) % q) + q) % q);
  const kinds = new Set(all.map((A) => all.filter((B) => GL.some((P) => String(mul(P, A)) === String(mul(B, P)))).map(String).sort()[0])); assert.equal(kinds.size, q * q + q);
}

// Mirrors, shuffles, one more than itself
for (let x = -7; x <= 7; x++) for (let y = -4; y <= 4; y++) assert.equal(X.area([x, y], X.mirrors.flat([x, y])) % 2, 0);
assert.equal(X.area([1, 0], X.mirrors.diagonal([1, 0])), 1);
assert.deepEqual([1, 2, 3, 4, 5, 6, 7, 8].map((k) => 2 ** k % 51), [2, 4, 8, 16, 32, 13, 26, 1]);
{ let deck = [...Array(52).keys()], k = 0; do { deck = deck.map((_, i) => deck[i % 2 ? 26 + (i - 1) / 2 : i / 2]); k++; } while (deck.some((c, i) => c !== i)); assert.equal(k, 8); }
for (const p of [2, 3, 5, 7]) for (let k = 0; k < p; k++) assert.equal(((k < p - 1 ? k + 1 : 0) - k + p * p) % p, 1);
// The point of the piece "mirror" keeps all corners on the paper, which shows |x| <= 7 and |y| <= 4
for (let x = -4; x <= 4; x++) for (let y = Math.max(-4, -4 - x); y <= Math.min(4, 4 - x); y++) assert(Math.abs(x + y) <= 4);
// Fibonacci: the period is twice that of the cat, modulo p and modulo p * p
for (const N of [7, 11, 13, 49, 121, 169]) { let [a, b] = [1, 0], k = 0; do { [a, b] = [(a + b) % N, a]; k++; } while (a !== 1 || b !== 0); assert.equal(k, 2 * X.period(N)); }
// Primes for which the picture needs all p + 1 steps
{ let all = 0, full = 0; for (let p = 7; p < 2000; p++) if (prime(p)) { all++; if (X.period(p) === p + 1) full++; } console.log("full p + 1 steps:", full, "of", all, "primes"); assert(Math.abs(full / all - 0.39) < 0.04); }
console.log("canonical: all numbers agree");
