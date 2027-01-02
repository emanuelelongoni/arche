// By numbers: what the pieces and the text say.
import assert from "node:assert/strict";
import * as X from "./math.js";
const same = assert.deepEqual, mod = (a, n) => ((a % n) + n) % n;

// nets and votes
for (let n = 1; n <= 3000; n++) assert.equal(X.nets(n).length, X.weigh(n), `${n}`);
same([1, 2, 3, 5, 7, 21, 25, 65, 15625, 1105].map((n) => X.nets(n).length), [1, 1, 0, 2, 0, 0, 3, 4, 7, 8]);
let first = 0; for (let n = 1; !first; n++) if (X.weigh(n) === 12) first = n; assert.equal(first, 5525);
same([5 ** 3 * 169, 5 ** 5 * 13], [21125, 40625]);
for (const z of [[2, 1], [3, 2], [2, 2], [4, 1]]) { const n = X.area(z); let k = 0; for (let x = 0; x < n; x++) for (let y = 0; y < n; y++) k += X.inNet([x, y], z); assert.equal(k, n); } // one dot in n
same(X.times([1, 2], [1, -1]), [3, 1]), same(X.times([0, 2], [1, -1]), [2, 2]);

// circle: dots counted one by one; the two bounds of the text
for (let r = 1; r <= 30; r++) { let d = 0; for (let x = -r; x <= r; x++) for (let y = -r; y <= r; y++) d += x * x + y * y <= r * r; const G = X.netsUpTo(r * r), N = r * r; assert.equal(4 * G + 1, d); assert(Math.PI * (r - Math.SQRT1_2) ** 2 <= d && d <= Math.PI * (r + Math.SQRT1_2) ** 2); let s = 0; for (let k = 1; k <= r; k += 2) s += (k % 4 === 1 ? 1 : -1) / k; assert(Math.abs(G / N - s) <= 2 / r); }

// base -1 + i
const seen = new Set();
for (let w = 0; w < 4096; w++) { const d = [...w.toString(2)].reverse().map(Number), z = X.value(d); assert(!seen.has(z.join())); seen.add(z.join()); if (w) same(X.digitsOf(z), d); }
for (let x = -40; x <= 40; x++) for (let y = -40; y <= 40; y++) same(X.value(X.digitsOf([x, y])), [x, y]);
const LIST = { 1: [1, 0], 11: [0, 1], 11101: [-1, 0], 111: [0, -1], 1110: [1, 1], 10: [-1, 1], 110: [-1, -1], 111010: [1, -1], 1100: [2, 0], 1110100: [0, 2], 11100: [-2, 0], 100: [0, -2], 1111: [2, 1], 1110101: [1, 2], 11001: [-1, 2], 11111: [-2, 1], 11101011: [-2, -1], 11101001: [-1, -2], 101: [1, -2], 111011: [2, -1] };
assert.equal(Object.keys(LIST).length, 20); for (const [w, z] of Object.entries(LIST)) assert.equal(X.word(X.digitsOf(z)), w);
for (let n = -300; n <= 300; n++) { const w = X.word(X.digitsOf([n, 0])); if (n) assert(w.padStart(Math.ceil(w.length / 4) * 4, "0").match(/.{4}/g).every((b) => ["0000", "0001", "1100", "1101"].includes(b))); }
assert.equal(X.word(X.digitsOf([-1, 0])).padStart(8, "0"), "00011101");

// the island: one dot of each kind; half a turn; the copies fill a window
for (let k = 0; k <= 9; k++) {
  const D = X.dragon(k), b = X.power(k), here = new Set(D.map(String)), s = D.reduce((a, z) => X.plus(a, z), [0, 0]).map((v) => (2 * v) / D.length);
  assert.equal(here.size, 2 ** k); for (const z of D) assert(here.has(String([s[0] - z[0], s[1] - z[1]])));
  for (let i = 0; i < D.length; i++) for (let j = 0; j < Math.min(i, 40); j++) assert(!X.inNet([D[i][0] - D[j][0], D[i][1] - D[j][1]], b));
}

// the message
same(X.DIAMOND.map(X.hour).sort((a, b) => a - b), Array.from({ length: 13 }, (_, i) => i));
same(X.PUSHES.map(X.hour), [1, 5, 12, 8]);
same(X.WEIGHTS.map((w) => X.PUSHES.map((p) => (w * X.hour(p)) % 13)), [[1, 5, 12, 8], [2, 10, 11, 3], [4, 7, 9, 6]]);
for (let i = 0; i < X.MAIL.length; i++) { const { sent, place, push } = X.MAIL[i]; assert.equal(X.sum(sent), 0); let ok = 0; for (let a = 0; a < 3; a++) for (let b = 0; b < 4; b++) if (X.mailSays(i, a, b).includes("leaves $0$")) ok++, same([a, b], [place, push]); assert.equal(ok, 1); }

// triangle paper
const T = (n) => { let k = 0; for (let h = 1; h * h <= n; h++) for (let j = 0; j * j <= n; j++) k += h * h + h * j + j * j === n; return k; }, vote = (n) => { let s = 0; for (let d = 1; d <= n; d++) if (n % d === 0) s += [0, 1, -1][d % 3]; return s; };
for (let n = 1; n <= 2000; n++) assert.equal(T(n), vote(n));
same(Array.from({ length: 30 }, (_, i) => i + 1).filter((n) => T(n)), [1, 3, 4, 7, 9, 12, 13, 16, 19, 21, 25, 27, 28]);
let t = 0; for (let n = 1; !t; n++) if (T(n) > 2) t = n; assert.equal(t, 49), same([T(91), 25 + 15 + 9], [4, 49]);
let L = 0; for (let d = 1; d < 300001; d++) L += [0, 1, -1][d % 3] / d; assert(Math.abs(L - Math.PI / 3 / Math.sqrt(3)) < 1e-5);
console.log("gaussian: all right");
