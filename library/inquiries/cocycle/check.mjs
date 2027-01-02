// By numbers: what the pieces and the text say.
import assert from "node:assert/strict";
import * as X from "./math.js";
// the date line: on a round trip the jumps make up for the watch, wherever the line is
for (let line = 0; line < 23; line++) for (const d of [1, -1]) {
  let sum = 0;
  for (let i = 0; i < 24; i++) sum += X.ahead(d * (i + 1), line) - X.ahead(d * i, line) - d;
  assert.equal(sum, -24 * d);
}
// bells
const gcd = (a, b) => (b ? gcd(b, a % b) : a);
for (let k = 1; k < 40; k++) assert.equal(Array.from({ length: k }, (_, d) => d).filter((d) => X.fits(d, k)).length, gcd(24, k) === 1 ? 1 : 0);
assert(X.fits(2, 7) && X.fits(1, 5));
for (let x = 0; x < 24; x++) { const z = Array.from({ length: 24 }, (_, z) => z).filter((z) => x + z >= 24).length; assert.equal(z, x); assert.equal((x + 24 * X.mod(-5 * z, 7)) % 168, (49 * x) % 168); }
// signs for eight units, and for four (rows with x3 = 0)
for (let d = 1; d < 8; d++) for (let x = 0; x < 8; x++) for (let y = 0; y < 8; y++) assert.equal((X.sign(x, y) + X.sign(x ^ d, y ^ d) + X.sign(x, y ^ d) + X.sign(x ^ d, y)) % 2, 1);
for (let x = 0; x < 8; x++) for (let y = 0; y < 8; y++) for (let z = 0; z < 8; z++) assert.equal(X.left(x, y, z) !== X.right(x, y, z), new Set([0, x, y, z, x ^ y, x ^ z, y ^ z, x ^ y ^ z]).size === 8);
// the calendar
const D = (n) => 365 * n + Math.floor(n / 4) - Math.floor(n / 100) + Math.floor(n / 400), errors = new Set();
for (let m = 0; m < 450; m++) for (let n = 0; n < 450; n++) { const e = D(m + n) - D(m) - D(n); assert(e >= -1 && e <= 2); errors.add(e); }
for (let n = 0; n < 4000; n++) assert(Math.abs(D(n) - 365.2425 * n) < 2);
// the rules in the piece nearly add, and the root of two
for (const a of [0.618, 1.27, -0.45]) { const f = X.noisy(a); for (let m = 0; m < 200; m++) for (let n = 0; n < 200; n++) assert(Math.abs(f(m + n) - f(m) - f(n)) <= 4); }
const root = (n) => { let m = 0; while ((m + 1) ** 2 <= 2 * n * n) m++; return m; };
assert.deepEqual([1, 2, 3, 4, 5, 6, 7, 8].map(root), [1, 2, 4, 5, 7, 8, 9, 11]);
for (let n = 1; n < 400; n++) assert([2 * n - 1, 2 * n - 2].includes(root(root(n))));
for (const a of [0.5, Math.SQRT2, 1.5, Math.sqrt(5)]) for (const b of [0.5, Math.SQRT2, 1.5, Math.sqrt(5)]) for (let n = 1; n < 500; n++) assert(Math.abs(X.floor(a)(X.floor(b)(n)) - X.floor(b)(X.floor(a)(n))) < 1 + Math.max(a, b));
// strange clocks
for (const k of [0, 0.5, 0.95]) for (const w of [0, 0.07, 0.3, 0.5]) {
  const F = X.clock(w, k), r = X.speed(w, k, 4000);
  let t = 0;
  for (let n = 1; n < 300; n++) { t = F(t); assert(Math.abs(t - n * r) < 1.1); }
  if (k && Math.abs(w) <= k / 2 / Math.PI) assert(Math.abs(r) < 1e-3);
  else if (w) assert(r > 1e-3);
}
{
  const bend = (stay, from, to) => (t) => { const m = Math.floor(t - stay), s = t - m; return m + (s < from ? stay + ((s - stay) * (to - stay)) / (from - stay) : to + ((s - from) * (stay + 1 - to)) / (stay + 1 - from)); };
  const G = bend(-0.5, -0.1, 0.4), F = bend(0, 0.4, 0.9);
  assert(Math.abs(G(0.5) - 0.5) < 1e-12 && F(0) === 0 && Math.abs(F(G(-0.1)) - 0.9) < 1e-12);
  for (const H of [F, G]) for (let t = -2; t < 2; t += 0.01) assert(H(t + 0.01) > H(t) && Math.abs(H(t + 1) - H(t) - 1) < 1e-9);
}
// words
let level = [""], words = [""];
for (let i = 0; i < 5; i++) { level = level.flatMap((w) => [..."abAB"].map((c) => X.reduce(w + c)).filter((v) => v.length > w.length)); words.push(...level); }
for (const u of words) { assert.equal(X.count(X.inverse(u)), 0 - X.count(u)); for (const v of words) assert(Math.abs(X.count(X.reduce(u + v)) - X.count(u) - X.count(v)) <= 1), assert(Math.abs(X.count(X.bracket(u, v))) <= 3); }
for (let n = 1; n < 9; n++) assert(X.count("ab".repeat(n)) === n && X.count("abAB".repeat(n)) === n);
assert.equal(X.reduce(X.bracket("abA", "BabAA") + X.bracket("Bab", "bb")), "abABabABabAB");
