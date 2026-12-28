// By numbers: what the pieces and the text say.
import assert from "node:assert/strict";
import * as X from "./math.js";
const near = (a, b, e) => assert(Math.abs(a - b) <= e, `${a} is not near ${b}`);
const range = (a, b) => Array.from({ length: b - a + 1 }, (_, i) => a + i);

// the rulers
const records = (u, n) => {
  const out = [X.mark(u, 1)];
  while (out.length < n && out.at(-1).gap) {
    const m = X.nearer(u, out.at(-1).q, out.at(-1).gap);
    if (!m) break;
    out.push(m);
  }
  return out;
};
assert.deepEqual(records(X.units.root, 6).map((m) => [m.q, m.p]), [[1, 1], [2, 3], [5, 7], [12, 17], [29, 41], [70, 99]]);
assert.deepEqual(records(X.units.inch, 9).slice(-2).map((m) => [m.q, m.p, m.gap]), [[13, 33, 0.02], [50, 127, 0]]);
for (const q of range(1, 49)) assert(Math.abs(X.mark(X.units.inch, q).gap) >= 0.02);
// Dirichlet: among the first N marks one gap is below 1/N
for (const N of [2, 5, 10, 57, 300]) for (const a of [Math.SQRT2, Math.PI, Math.E]) assert(range(1, N).some((q) => Math.abs(q * a - Math.round(q * a)) < 1 / N));

// the figures: the fourth corners are the old ones times 2 cos - 1
for (const n of range(3, 40)) {
  const P = X.polygon(n, 1), Q = X.inner(P), c = 2 * Math.cos((2 * Math.PI) / n) - 1;
  P.forEach((p, i) => (near(Q[i][0], c * p[0], 1e-12), near(Q[i][1], c * p[1], 1e-12)));
  if (n === 5 || n > 6) assert(Math.abs(c) < 1 && Math.abs(c) > 0.2);
}
const g = 2 * Math.cos((2 * Math.PI) / 5);
near(g * g, 1 - g, 1e-12), near(g ** 3, 2 * g - 1, 1e-12), near(g ** 4, 2 - 3 * g, 1e-12), near(g ** 5, 5 * g - 3, 1e-12);
near(1.3247 ** 3, 1.3247 + 1, 1e-3);
const deg = (Math.acos(1 / 3) * 180) / Math.PI;
near(deg, 70.53, 0.005), near(360 - 5 * deg, 7.36, 0.005);

// the sums
near(X.sums.A.value(3) / 16, 1 / 256 + 1 / 65536 + 2 ** -32, 1e-15);
{ let s = 0; let a = 2n; for (let i = 0; i < 6; i++) (s += 1 / Number(a)), (a = a * a - a + 1n); assert(1 - s > 0 && 1 - s < 1e-12); }
{ let num = 0n, den = 1n, a = 2n; for (let i = 1; i <= 6; i++) { num = num * a + den; den *= a; a = a * a - a + 1n; assert.equal(den - num, 1n); assert.equal(X.sums.B.den(i), den); } }
assert.deepEqual(range(1, 6).map((n) => +X.sums.e2.value(n).toPrecision(2)), [4.4, 4.8, 6.3, 9.3, 15, 24]);
assert.deepEqual(range(1, 6).map((n) => +X.sums.e3.value(n).toPrecision(3)), [16.1, 23.2, 42.5, 89.1, 202, 485]);
for (const n of range(1, 12)) assert(X.sums.e.value(n) < 1 / n && X.sums.e.value(n) > 1 / (n + 1));
near(X.sums.e.value(3), 6 * (Math.E - 1 - 1 - 1 / 2 - 1 / 6), 1e-12);
// the trick with e and 1/e: the sizes and the signs
for (const n of range(1, 12)) { let t = 1, s = 0; for (let k = n + 1; k < n + 40; k++) (t /= k), (s += k % 2 ? -t : t); assert(Math.sign(s) === (n % 2 ? 1 : -1) && Math.abs(s) < 1 / (n + 1)); }

// the areas u e - v, exactly
const combination = (s, n) => {
  let G0 = 0n, G1 = 0n;
  for (let j = n; j <= 2 * n; j++) { const c = (j % 2 ? -1n : 1n) * BigInt(s) ** BigInt(2 * n - j); G0 += c * X.hump(n, j); G1 += c * X.hump(n, j) * (j % 2 ? -1n : 1n); }
  return [G1, -G0];
};
assert.deepEqual(range(1, 4).map((n) => combination(1, n)), [[-1n, 3n], [7n, -19n], [-71n, 193n], [1001n, -2721n]]);
assert.deepEqual(combination(2, 4).map((v) => (v < 0n ? -v : v)).map((v, i) => v * [4256n, 576n][i]).every((v, i, l) => v === l[0]), true);
const hump = (s, n) => s ** (2 * n + 1) * X.area((x) => ((x * (1 - x)) ** n / Number(X.fact(n))) * Math.exp(s * x), 0, 1);
for (const n of [1, 2, 3]) { const [u, v] = combination(1, n); near(Number(u) * Math.E + Number(v), hump(1, n), 1e-11); }
assert.deepEqual(range(1, 10).map((n) => +hump(3, n).toPrecision(2)), [25, 21, 13, 6.5, 2.6, 0.89, 0.26, 0.07, 0.016, 0.0035]);

// the circle
for (const [a, b] of [[10, 1], [484, 49]]) for (const n of range(1, 12)) assert.equal(typeof X.whole(a, b, n), "bigint");
assert.deepEqual(range(1, 5).map((n) => X.whole(10, 1, n)), [4n, 4n, 0n, -40n, -720n]);
// with the true value of pi^2 the formula gives the area
for (const n of [1, 2, 3]) { let s = 0; for (let k = Math.ceil(n / 2); k <= n; k++) s += (k % 2 ? -1 : 1) * (Math.PI ** 2) ** (n - k) * Number(X.hump(n, 2 * k)); near(2 * s, Math.exp(X.lnRefute(Math.PI ** 2, n)), 1e-9); }
assert.deepEqual([X.enough(10), X.enough(484)], [5, 324]);
near(Math.exp(X.lnRefute(10, 5)), 0.86, 0.005);

// close fractions
for (const q of range(1, 3000)) { const p = Math.round(q * Math.SQRT2); assert(Math.abs(p * p - 2 * q * q) >= 1 && Math.abs(Math.SQRT2 - p / q) >= 1 / (4 * q * q)); }
assert(X.digits(60).startsWith("41421356237309504880168872420969807856967187537694"));
assert.deepEqual([1, 2, 5, 6, 23, 24, 119, 120, 719, 720].map(X.block), [1, 2, 2, 3, 3, 4, 4, 5, 5, 6]);

// Hermite's numbers
assert.deepEqual(X.hermite(2), [34n, 92n, 250n]);
assert.deepEqual(X.hermite(3), [6272n, 17049n, 46344n]);
for (const p of [3, 5, 7, 11, 13]) { const F = X.hermite(p), q = BigInt(p); assert(F[0] % q !== 0n && F[1] % q === 0n && F[2] % q === 0n); }
near(X.error(3, 1), 6272 * Math.E - 17049, 1e-9), near(X.error(3, 2), 6272 * Math.E ** 2 - 46344, 1e-9);
assert(Math.abs(X.error(3, 1)) < 0.064 && Math.abs(X.error(3, 2)) < 0.16);
near(28 * Math.abs(X.error(2, 1)) + 8 * Math.abs(X.error(2, 2)), 22, 0.5);
near(8 * Math.E ** 2 - 28 * Math.E + 17, 0.00056, 5e-6);

// the least common multiple, the primes, ln 2
assert.deepEqual(range(1, 10).map((n) => Number(X.lcm(n))), [1, 2, 6, 12, 60, 60, 420, 840, 2520, 2520]);
for (const n of range(1, 60)) assert(X.lcm(2 * n + 1) >= 4n ** BigInt(n));
const primes = (N) => { const s = new Uint8Array(N + 1), out = []; for (let i = 2; i <= N; i++) if (!s[i]) { out.push(i); for (let j = 2 * i; j <= N; j += i) s[j] = 1; } return out; };
assert.equal(primes(999999).length, 78498);
assert.equal(Math.ceil((499999 * Math.log(4)) / Math.log(999999)), 50172);
for (const n of range(1, 200)) { assert(primes(n).reduce((a, p) => a * BigInt(p), 1n) <= 4n ** BigInt(n)); assert(X.ln(X.lcm(n)) <= n * Math.log(4) + Math.sqrt(n) * Math.log(n) + 1e-9); }
const product = (k, n) => Math.exp(X.ln(X.attempts[k].price(n)) + X.attempts[k].lnArea(n));
assert.deepEqual(range(1, 7).map((n) => +product("hump", n).toPrecision(2)), [0.23, 0.27, 0.29, 0.9, 0.61, 1.6, 4.7]);
for (const n of range(1, 40)) assert(X.ln(X.lcm(2 * n + 1)) + X.attempts.hump.lnArea(n) >= Math.log(0.5));
near(product("legendre", 1), 3 * Math.LN2 - 2, 1e-9), near(product("legendre", 2) / 2, 13 * Math.LN2 - 9, 1e-9);
near(product("hump", 1), 2 * (1.5 - 2 * Math.LN2), 1e-9);

// the last problems
near(1.5 ** 12, 129.7, 0.05);
near(primes(2000).reduce((t, p) => (t * p * p) / (p * p - 1), 1), Math.PI ** 2 / 6, 1e-3);
near(Math.E ** 3, 20.08, 0.01);
{
  // no fraction comes as near to e as 1/(4q³); from q = 20000 on the rounding of the machine would count
  for (let q = 1; q < 20000; q++) assert(Math.abs(Math.E - Math.round(Math.E * q) / q) * 4 * q ** 3 > 1, `e and ${q}`);
}
