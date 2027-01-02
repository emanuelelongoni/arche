// By numbers: what the pieces and the text say.
import assert from "node:assert/strict";
import * as X from "./math.js";
const same = assert.deepEqual, mod = (a, n) => ((a % n) + n) % n, own = (n) => Array.from({ length: n }, (_, x) => x).filter((x) => (x * x - x) % n === 0);

// endings
same(own(10), [0, 1, 5, 6]), same(own(100), [0, 1, 25, 76]), same(own(1000), [0, 1, 376, 625]), same(own(12), [0, 1, 4, 9]), same(own(7), [0, 1]);
const grow = (s, k) => { const d = [s]; while (d.length < k) { assert.equal(Array.from({ length: 10 }, (_, x) => x).filter((x) => X.keeps([...d, x])).length, 1); d.push(X.nextDigit(d)); } return d; };
const a = grow(6, 40), b = grow(5, 40);
assert.equal(X.ending(a) + X.ending(b), 10n ** 40n + 1n);
assert(X.write(a).endsWith("7743740081787109376") && X.write(b).endsWith("2256259918212890625"));
let e = 6n; for (let k = 1; k <= 32; k *= 2) { assert.equal(mod2(e * e - e, 10n ** BigInt(k)), 0n); e = 3n * e * e - 2n * e * e * e; }
function mod2(x, n) { return ((x % n) + n) % n; }
assert.equal(3 * 76 ** 2 - 2 * 76 ** 3, -860624), assert.equal(176 * 3276, 576576), assert.equal(77 * 77 % 100, 29), assert.equal(376 * 376, 141376);

// clocks: 2^r for r different primes; the law on divisors
for (let n = 2; n <= 400; n++) {
  let r = 0, m = n; for (let p = 2; m > 1; p++) if (m % p === 0) { r++; while (m % p === 0) m /= p; }
  const list = own(n); assert.equal(list.length, 2 ** r);
  for (const x of list) if (x > 1) { const u = X.gcd(x, n), v = X.gcd(x - 1, n); assert(u * v === n && u > 1 && v > 1); }
}
assert.equal((76 * 13 + 25 * 3) % 100, 63), same([63 % 25, 63 % 4], [13, 3]), assert.equal(8 * 72 % 100, 76);

// two clocks: only the pairs with the same remainder by the common divisor occur
for (const [m, n] of [...X.PAIRS, [260, 365]]) { const seen = new Set(), g = X.gcd(m, n); for (let x = 0; x < (m * n) / g; x++) seen.add(`${x % m},${x % n}`); assert.equal(seen.size, (m * n) / g); for (const s of seen) { const [r, t] = s.split(","); assert((r - t) % g == 0); } }
assert.equal((260 * 365) / X.gcd(260, 365), 18980), assert.equal(18980, 52 * 365), same([365 % 20, 365 % 13], [5, 1]);
same([8 % 6, 8 % 10, 8 % 15], [2, 8, 8]);
// two by two is enough: all triples of wishes for a few triples of numbers
for (const M of [[6, 10, 15], [4, 6, 9], [4, 8, 12], [6, 6, 10]]) { const L = 360; for (let r = 0; r < M[0]; r++) for (let s = 0; s < M[1]; s++) for (let t = 0; t < M[2]; t++) { const w = [r, s, t], ok = (k) => Array.from({ length: L }, (_, x) => x).some((x) => k.every((i) => x % M[i] === w[i])); if (ok([0, 1]) && ok([0, 2]) && ok([1, 2])) assert(ok([0, 1, 2])); } }

// the walk
const walk = [2]; while (walk.length < 11) walk.push((walk.at(-1) ** 2 + 1) % 2021);
same(walk, [2, 5, 26, 677, 1584, 996, 1727, 1555, 910, 1512, 394]);
same([1, 2, 3, 4, 5].map((i) => walk[2 * i] - walk[i]), [21, 1558, 1050, -674, -602]);
same([21, 1558, 1050, 674, 602].map((d) => X.gcd(d, 2021)), [1, 1, 1, 1, 43]);
same(X.shadow(43n)[0], [2n, 5n, 26n, 32n, 36n, 7n]);
for (const [n, p] of X.NUMBERS) { let i = 1; for (;; i++) { const [x, y] = X.walkers(n, i); if (X.bgcd(y - x, n) !== 1n) { assert.equal(X.bgcd(y - x, n), p); break; } } assert(i <= p && i <= 45); }
for (let p = 2; p < 200; p++) { let i = 1; while (i <= p) { const [x, y] = X.walkers(BigInt(p), i); if (x === y) break; i++; } assert(i <= p); }
const F8 = 2n ** 256n + 1n; assert.equal(F8 % 1238926361552897n, 0n), assert.equal(String(F8).length, 78);
same([988 ** 2 % 2021, 1505 ** 2 % 2021, 21 * 47, 23 * 43, (2 * 1505 - 1) % 2021], [1, 1505, 987, 989, 988]);

// the clubs
for (const [n, parts] of X.CLOCKS) { const c = X.corners(n, parts); same([...c].sort((x, y) => x - y), own(n)); c.forEach((x, s) => c.forEach((y, t) => { assert.equal(X.both(n, x, y), c[s & t]), assert.equal(X.atLeast(n, x, y), c[s | t]), assert.equal(X.either(n, x, y), c[s ^ t]); })); }
same([1, 2, 4].map((s) => X.corners(360, [8, 9, 5])[s]), [225, 280, 216]);

// the repair
for (let i = -40; i <= 60; i++) { const x = i / 20, d = x * x - x, r = X.repair(x); assert(Math.abs(r - x + (2 * x - 1) * d) < 1e-9 && Math.abs(r * r - r - 4 * d ** 3 + 3 * d * d) < 1e-9); const u = 2 * x - 1; assert(Math.abs(2 * r - 1 - (3 * u - u ** 3) / 2) < 1e-9); }
const g = (1 + Math.sqrt(5)) / 2; assert(Math.abs(X.repair(g) - 1 + g) < 1e-12 && Math.abs(X.repair(1 - g) - g) < 1e-12);
for (let i = -61; i <= 161; i++) { let x = i / 100; if (i === 50) continue; for (let k = 0; k < 400; k++) x = X.repair(x); assert(Math.abs(x) < 1e-9 || Math.abs(x - 1) < 1e-9, `${i}`); }

// the turning line
for (let t = 0; t < 7; t += 0.3) { const c = Math.cos(t), s = Math.sin(t), E = [(1 + c) / 2, s / 2, s / 2, (1 - c) / 2], Q = [E[0] ** 2 + E[1] * E[2], E[0] * E[1] + E[1] * E[3], E[2] * E[0] + E[3] * E[2], E[2] * E[1] + E[3] ** 2]; Q.forEach((v, i) => assert(Math.abs(v - E[i]) < 1e-12)); assert(Math.abs(E[0] - Math.cos(t / 2) ** 2) < 1e-12); }

// cubes
const cubes = (n) => Array.from({ length: n }, (_, x) => x).filter((x) => mod(x * x * x - x, n) === 0);
same(cubes(100), [0, 1, 24, 25, 49, 51, 75, 76, 99]), same([10, 1000, 10000].map((n) => cubes(n).length), [6, 15, 15]), assert.equal(24 ** 3, 13824);
console.log("split-ring: all right");
