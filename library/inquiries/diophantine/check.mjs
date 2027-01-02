// By numbers: what the pieces and the text say.
import assert from "node:assert/strict";
import * as X from "./math.js";
const same = assert.deepEqual, near = (a, b, e) => assert(Math.abs(a - b) <= e, `${a} is not ${b}`);
const sq = X.isSquare, range = (a, b) => Array.from({ length: b - a + 1 }, (_, i) => a + i), mod = (a, m) => ((a % m) + m) % m;
const power = (n, p) => { while (n % p === 0) n /= p; return n === 1; };

// the long search
same(X.pell(991), [379516400906811930638014896080n, 12055735790331359447442538767n]);
same([2, 13, 61, 991].map((d) => X.digits(X.pell(d)[1])), [1, 3, 9, 29]);
same(X.pell(61), [1766319049n, 226153980n]);
same([992, 3965, 31 ** 2, 32 ** 2, 63 ** 2], [991 + 1, 991 * 4 + 1, 961, 1024, 3969]);
assert.equal(X.digits(BigInt(4e17) * 10n ** 9n), 27);
for (let d = 2; d < 60; d++) if (!sq(d)) {
  let y = 1;
  while (!sq(d * y * y + 1)) y++;
  assert.equal(X.pell(d)[1], BigInt(y));
}
for (const x of range(0, 40)) for (const y of range(0, 40)) for (const z of range(1, 40)) assert(x * x + y * y !== 3 * z * z && x * x + y * y + z * z !== 7 && (x * x + y * y + z * z) % 8 !== 7);

// remainders
for (const m of range(2, 300)) {
  assert(X.fits("two", m).length);
  if (m < 200) assert(X.fits("cube", m).length, `the divisor ${m}`);
}
same(range(2, 13).filter((m) => !X.fits("five", m).length), [4, 5, 8, 10, 12]);
same(range(2, 13).filter((m) => !X.fits("seven", m).length), [7]);
for (const x of range(-2000, 2000)) if (x ** 3 + 7 >= 0) assert(!sq(x ** 3 + 7));

// between two neighbours
same(range(-1, 6).map((x) => 1 + x + x ** 2 + x ** 3 + x ** 4), [1, 1, 5, 31, 121, 341, 781, 1555]);
for (const x of range(-300, 300)) {
  const N = 1 + x + x ** 2 + x ** 3 + x ** 4, u = 2 * x * x + x;
  assert.equal(4 * N - u * u, 2 * x * x + (x + 2) ** 2);
  assert((u + 1) ** 2 - 4 * N === (x - 3) * (x + 1));
  assert.equal(sq(N), [-1, 0, 3].includes(x));
}
same([55 ** 2, 4 * 781, 56 ** 2, 1 + 7 + 49 + 343], [3025, 3124, 3136, 400]);

// triangles
const all = new Map();
for (const m of range(2, 40)) for (const n of range(1, m - 1)) {
  const t = X.triangle(m, n), g = t.reduce(X.gcd);
  assert.equal(t[0] ** 2 + t[1] ** 2, t[2] ** 2);
  if (X.gcd(m, n) === 1) assert.equal(g, m % 2 && n % 2 ? 2 : 1);
  if (X.gcd(m, n) === 1 && (m + n) % 2) assert(!all.has(String(t))), all.set(String(t), 1);
}
for (const b of range(1, 700)) for (const a of range(1, 700)) if (b % 2 === 0 && X.gcd(a, b) === 1) {
  const c = Math.sqrt(a * a + b * b);
  if (Number.isInteger(c) && c < 700) assert(all.has(`${a},${b},${c}`));
}
same(X.triangle(125, 54), [12709, 13500, 18541]);
same(X.triangle(5, 2), [21, 20, 29]);
same(X.triangle(3, 1), [8, 6, 10]);
near(1.29 ** 3 - 2, 0.383 ** 2, 1e-12);
near(5 - 2.7 * 1.71, 0.383, 1e-12);
for (const t of [0.5, 0.3, -0.7, 2]) {
  const q = 1 + t + t * t, x = (1 - t * t) / q, y = (2 * t + t * t) / q;
  near(x * x + x * y + y * y, 1, 1e-12), near(y, t * (x + 1), 1e-12);
}

// fourth powers
for (const [x, y, z] of [[7, 5, 55], [17, 8, 296], [239, 104, 58136]]) assert.equal(BigInt(x) ** 4n + BigInt(y) ** 4n, BigInt(z) ** 2n + 1n);
for (const x of range(2, 20)) for (const y of range(2, 20)) {
  const v = X.miss(x, y);
  assert(v.near > 0 && Math.abs(v.at ** 2 - v.s) === v.near);
  assert.equal(v.near === 1, ["7,5", "5,7", "13,13", "17,8", "8,17"].includes(`${x},${y}`), `${x}, ${y}`);
}

// the tree
const seen = new Set(), go = (t) => {
  if (t[2] > 3000n || seen.has(String(t))) return;
  seen.add(String(t));
  const [x, y, z] = t;
  assert.equal(x * x + y * y + z * z, 3n * x * y * z);
  assert(X.swap(t, 0)[2] > z && X.swap(t, 1)[2] > z);
  if (y > 1n) assert(X.swap(t, 2)[2] < z && y < z && 3n * x * y - z < y);
  for (const i of [0, 1, 2]) go(X.swap(t, i));
};
go([1n, 1n, 1n]);
let found = 0;
for (const x of range(1, 3000)) for (let y = x; y <= 3000 && 3 * x * y <= 6000 + 3 * y; y++) {
  const D = (3 * x * y) ** 2 - 4 * (x * x + y * y);
  if (!sq(D)) continue;
  for (const z of new Set([(3 * x * y - Math.sqrt(D)) / 2, (3 * x * y + Math.sqrt(D)) / 2])) if (z >= y && z <= 3000) found++, assert(seen.has(`${x},${y},${z}`));
}
assert.equal(found, seen.size);
for (const t of [[5n, 29n, 433n], [29n, 433n, 37666n], [13n, 194n, 7561n]]) {
  let s = t, k = 0;
  while (s[2] > 1n) s = X.swap(s, 2), k++;
  assert(k >= 4);
}
const seven = range(1, 400).filter((y) => sq(2 * y * y + 7)).map((y) => [Math.sqrt(2 * y * y + 7), y]);
same(seven, [[3, 1], [5, 3], [13, 9], [27, 19], [75, 53], [157, 111], [437, 309]]);
for (const k of range(1, 12)) for (const x of range(1, 30)) for (const y of range(x, 30)) for (const z of range(y, 200)) if (x * x + y * y + z * z === k * x * y * z) assert([1, 3].includes(k));

// the street
same(range(1, 300).filter((N) => X.friend(N).d === 0).map((N) => [N, X.friend(N).n]), [[1, 1], [8, 6], [49, 35], [288, 204]]);
same([29718n ** 2n - 61n * 3805n ** 2n, 2n * 29718n ** 2n + 1n, 2n * 29718n * 3805n], [-1n, 1766319049n, 226153980n]);
same([1522 * 39, 1522 * 5 / 2, 1522 * 39 / 2 + 39], [59358, 3805, 29718]);
for (const v of X.small) for (const w of X.small) if (v[0] > w[0] && v[2] === w[2]) {
  const [p, q] = X.quotient(v, w), k = v[2], whole = p % k === 0 && q % k === 0, text = X.talk([v, w]);
  assert.equal(p * p - 7 * q * q, k * k);
  assert.equal(whole, text.includes("whole"));
  if (mod(v[0] - w[0], Math.abs(k)) === 0 && mod(v[1] - w[1], Math.abs(k)) === 0) assert(whole);
  if (whole) {
    const [, x, s, y] = text.match(/is \$(-?\d+) ([+-]) (\d+)/);
    assert.equal(x * x - 7 * y * y, 1);
    near(+x + (s === "-" ? -1 : 1) * y * Math.sqrt(7), (v[0] + v[1] * Math.sqrt(7)) / (w[0] + w[1] * Math.sqrt(7)), 1e-6);
  }
}
for (const d of [2, 7, 13, 61, 991]) for (const N of [1, 5, 50, 500]) {
  const r = Math.sqrt(d), y = range(1, N).find((y) => Math.abs(y * r - Math.round(y * r)) < 1 / N), x = Math.round(y * r);
  assert(y && Math.abs(x * x - d * y * y) <= 2 * r + 1);
}

// more numbers
const pairsWith = (c, top) => range(-3, top).flatMap((x) => (x ** 3 >= c && sq(x ** 3 - c) ? [[x, Math.sqrt(x ** 3 - c)]] : []));
same(pairsWith(2, 5000), [[3, 5]]);
same(pairsWith(11, 5000), [[3, 4], [15, 58]]);
for (const a of range(-9, 9)) for (const b of range(-9, 9)) {
  if ((a - b) % 2) continue;
  const [p, q] = X.cube(a, b);
  assert(Number.isInteger(p) && Number.isInteger(q) && p % 2 === 0 && q % 2 === 0);
  near(p * p + 11 * q * q, (a * a + 11 * b * b) ** 3 / 16, 1e-6);
}
same(range(-12, 12).flatMap((a) => range(-3, 3).filter((b) => (a - b) % 2 === 0 && String(X.cube(a, b)) === "8,2").map((b) => [a, b])), [[-1, -1]]);
same([1, -1, 2, -2, 4, -4, 8, -8].map((b) => (11 * b * b + 8 / b) / 3).map((v) => sq(v)), [false, true, true, false, false, false, false, false]);
same([1, -1, 2, -2, 4, -4, 8, -8].map((b) => 11 * b * b + 8 / b), [19, 3, 48, 40, 178, 174, 705, 703]);
near(3 / Math.sqrt(11), 0.9045, 1e-4), near(Math.sqrt(3) / 2, 0.866, 1e-3), near(Math.sqrt(12) / 2, 1.732, 1e-3);
same([X.spell(-1, -1), X.spell(8, 2), X.spell(0, -2), X.spell(3, 1), X.spell(-4, 0)], ["$\\frac{-1 - s}2$", "$4 + s$", "$-s$", "$\\frac{3 + s}2$", "$-2$"]);

// no last place
same([1, -1, 2, -2, 3, -3, 6, -6].map((x) => x ** 5 - 7 * x ** 3 + 4 * x - 6), [-8, -4, -22, 10, 60, -72, 6282, -6294]);
for (const n of range(1, 100)) {
  assert.equal(X.reports.composite(n, 1e9), n > 3 && range(2, n - 1).some((d) => n % d === 0));
  assert.equal(X.reports.power(n, 1e9), !power(n, 2));
  assert.equal(X.reports.square(n, 1e9), !sq(n));
}
same([1e3, 1e9].map((B) => range(1, 100).filter((n) => X.reports.square(n, B)).length), [76, 90]);

// the problems
for (const a of range(0, 30)) for (const b of range(0, 30)) if (Math.abs(2 ** a - 3 ** b) === 1) assert(["1,0", "1,1", "2,1", "3,2"].includes(`${a},${b}`));
for (const a of range(1, 1500)) for (const b of range(1, a)) if ((a * a + b * b) % (a * b + 1) === 0) assert(sq((a * a + b * b) / (a * b + 1)));
for (const [t] of all) { const [a, b] = t.split(","); assert(!sq((a * b) / 2)); }
assert.equal((-80538738812075974n) ** 3n + 80435758145817515n ** 3n + 12602123297335631n ** 3n, 42n);
