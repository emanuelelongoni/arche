// Tests by numbers of what the text and the pieces of "The price of a root" say.
import assert from "node:assert/strict";
import * as X from "./math.js";
const close = (a, b, e = 1e-9) => assert(Math.abs(a - b) < e, `${a} is not ${b}`), range = (n) => Array.from({ length: n }, (_, i) => i);
const r2 = Math.SQRT2, r3 = Math.sqrt(3), c = Math.cbrt(2);

// the calculator: the goals can be reached, √3 is never shown, and the display is right
const walk = (list) => list.split(" ").reduce((x, k) => X.keys[{ "+": "plus", "-": "minus", r: "root", t: "turn" }[k]](x), X.zero);
for (const [i, way, v] of [[0, "+ r -", r2 - 1], [1, "+ r t +", 1 + 1 / r2], [2, "+ + r + t", 1 / (1 + 2 * r2)]]) {
  assert(X.same(walk(way), X.targets[i].at), way);
  close(X.value(walk(way)), v);
}
assert.equal(X.keys.turn(X.zero), null);
// the decimals under the exact value are rounded correctly, also where floating numbers fail
{ let x = X.keys.plus(X.zero); for (let k = 0; k < 59; k++) x = X.keys.root(x); assert.equal(X.digits(x), "759250124.99401242"); }
assert.deepEqual(["+", "-", "+ r", "- r", "+ r -", "+ + + r", "+ + + r t -", "- r +"].map((s) => X.digits(walk(s))), ["1.00000000", "−1.00000000", "1.41421356", "−1.41421356", "0.41421356", "4.24264069", "−0.76429774", "−0.41421356"]);
{
  let level = [X.zero], count = 0;
  for (let k = 0; k < 9; k++) level = level.flatMap((x) => Object.values(X.keys).map((f) => f(x)).filter(Boolean)).filter((x) => ++count && Math.abs(X.value(x)) < 50);
  assert(level.every((x) => Math.abs(X.value(x) ** 2 - 3) > 1e-9));
}
close(Math.sqrt(3 + 2 * r2), 1 + r2);
close((1 - c + c * c) / 3, 1 / (1 + c)), close(c - 1, 1 / (1 + c + c * c));

// a square from rectangles: they have the right shape, fill the square and do not overlap
for (let p = 1; p < 9; p++) for (const q of [[1, 2], [1, 1], [2, 1], [3, 1]]) for (const other of [false, true]) {
  const t = X.plan(p, q, other);
  if (!t) { assert(p * p < (4 * q[0]) / q[1]); continue; }
  close(t.r + q[0] / q[1] / t.r, p);
  const all = X.tiles(p, q, other);
  assert.equal(all.length, t.count);
  close(all.reduce((s, [, , w, h]) => s + w * h, 0), p * p, 1e-8);
  for (const [x, y, w, h] of all) {
    assert(Math.abs(w / h - t.r) < 1e-9 || Math.abs(h / w - t.r) < 1e-9);
    assert(x > -1e-9 && y > -1e-9 && x + w < p + 1e-9 && y + h < p + 1e-9);
  }
  all.forEach(([x, y, w, h], i) => all.slice(0, i).forEach(([a, b, u, v]) => assert(x + w < a + 1e-9 || a + u < x + 1e-9 || y + h < b + 1e-9 || b + v < y + 1e-9)));
}
assert.equal(X.plan(3, [1, 1]).count, 6), close(X.plan(3, [1, 1]).r, (3 + Math.sqrt(5)) / 2);
assert.equal(X.plan(1, [-1, 1]).count, 0), close(X.plan(1, [-1, 1]).r, (1 + Math.sqrt(5)) / 2);
close((3 + r2) ** 2 - 6 * (3 + r2) + 7, 0), assert.equal(6 * (1 + 7), 48);
{ const r = (7 + Math.sqrt(5)) / 2; close(r * r - 7 * r + 11, 0); }

// worlds: partners exist for all numbers other than 0 exactly in the first and the third
assert.deepEqual(X.worlds.map((w) => X.members(w).slice(1).every((x) => X.partner(w, x))), [true, false, true, false]);
assert.deepEqual(X.times(X.worlds[3], [1, 1], [2, 1]), [0, 0]);
for (const w of X.worlds) for (const x of X.members(w)) for (const y of X.members(w)) for (const z of X.members(w)) assert.deepEqual(X.times(w, X.times(w, x, y), z), X.times(w, x, X.times(w, y, z)));
{ const w = X.worlds[2]; for (const x of [[1, 1], [1, 2]]) { const s = X.times(w, x, x); assert.deepEqual([(s[0] + x[0] + 2) % 3, (s[1] + x[1]) % 3], [0, 0]); } }
for (const p of [3, 5, 7, 11, 13]) {
  const squares = new Set(range(p - 1).map((i) => ((i + 1) ** 2) % p));
  assert.equal(squares.size, (p - 1) / 2);
  for (let d = 1; d < p; d++) if (!squares.has(d)) assert.equal(new Set([...squares, ...[...squares].map((s) => (s * d) % p)]).size, p - 1);
}

// x^6 + 108 and x^3 - 2
assert.equal(108 ** 2 / 5832, 2);
const times = (f, g) => { const h = Array(f.length + g.length - 1).fill(0); f.forEach((a, i) => g.forEach((b, j) => (h[i + j] += a * b))); return h; };
{
  const h = [[3 * c * c, 0, 1], [3 * c * c, 3 * c, 1], [3 * c * c, -3 * c, 1]].reduce(times);
  [108, 0, 0, 0, 0, 0, 1].forEach((x, i) => close(h[i], x, 1e-9));
}
for (const t of X.tables) {
  const m = t.a.length, n = t.b.length;
  const cells = t.a.map((_, i) => t.b.map((_, j) => { const hits = t.laws.filter(([, P]) => X.C.size(P(t.a[i], t.b[j])) < 1e-6).length; assert.equal(hits, 1); return X.colour(t, i, j); }));
  t.laws.forEach((_, k) => {
    const rows = new Set(cells.map((r) => r.filter((x) => x === k).length)), cols = new Set(range(n).map((j) => cells.filter((r) => r[j] === k).length));
    assert(rows.size === 1 && cols.size === 1);
    assert.equal(m * [...rows][0], n * [...cols][0]);
  });
}

// one key for two, and the bills
{ const d = r2 + r3; close((d + 1 / d) / 2, r3), close((d - 1 / d) / 2, r2); }
const fact = (n) => (n ? n * fact(n - 1) : 1);
const totals = X.bills.map((b) => {
  const G = X.group(b.gens), n = b.roots.length, seen = new Set();
  const go = (bought, total) => {
    const free = X.owned(G, bought);
    if (free.length === n) return seen.add(total);
    for (const i of range(n)) if (!free.includes(i)) go([...bought, i], total * X.price(G, bought, i));
  };
  go([], 1);
  assert.equal(seen.size, 1, b.name);
  assert.equal([...seen][0], G.length), assert.equal(fact(n) % G.length, 0);
  return G.length;
});
assert.deepEqual(totals, [20, 8, 5, 6, 120, 12]);
// as they are drawn, no two places to press overlap, nor two circles with the widest edge, and the circles are large enough for a number
for (const { roots, view } of X.bills) {
  const places = roots.map((z) => X.place(z, 185 / view)), [far, size] = X.marks(places);
  assert(size > 11), assert(places.every(([x, y]) => Math.max(Math.abs(x), Math.abs(y)) + Math.max(far, size + 3) < 210));
  places.forEach(([x, y], i) => places.slice(0, i).forEach(([a, b]) => assert(Math.hypot(x - a, y - b) >= 2 * Math.max(far, size + 3) - 1e-9)));
}
// the distance from √3: a walk of 176 steps ends a little further away than 0.00000001, where floating numbers say less
{
  const blocks = [1, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 1, 1, 17, 2, 112, 1, 2].reverse(), path = blocks.map((n) => "+ ".repeat(n)).join("t ").trim().split(" ");
  let x = X.zero;
  for (const k of path) { x = X.keys[k === "+" ? "plus" : "turn"](x); assert(x.flat().every((v) => `${v}`.length < 10)); }
  assert.equal(path.length, 176), assert.deepEqual(x[0], [169590482n, 97913111n]);
  assert(X.gap(x) > 10n ** 152n && Math.abs(X.value(x) - r3) < 1e-8), assert.equal(X.gapWords(X.gap(x)), "about 0.00000001");
  assert.equal(X.gapWords(X.gap(X.zero)), "about 1.73205081"), assert.equal(X.gapWords(X.gap(walk("+ r"))), "about 0.31783725"), assert.equal(X.gapWords(10n ** 152n - 1n), "less than 0.00000001");
}
// x^5 + x^4 - 4x^3 - 3x^2 + 3x + 1 is 1 + S1 + ... + S5, and the comparison of two sums by squaring
{ const S = [[2], [0, 1]]; for (let j = 1; j < 5; j++) { const a = [0, ...S[j]]; S[j - 1].forEach((c, i) => (a[i] -= c)); S.push(a); } const s = [1, 0, 0, 0, 0, 0]; S.slice(1).forEach((f) => f.forEach((c, i) => (s[i] += c))); assert.deepEqual(s, [1, 3, -3, -4, 1, 1]); }
assert(361 > 360 && 19 ** 2 === 361 && 4 * 90 === 360 && 10 * 11 === 110 && 5 * 18 === 90);
// the permutations of the piece keep simple equations between the roots
const mul = X.C.mul, add = X.C.add, neg = ([a, b]) => [-a, -b];
for (const [k, P] of [[0, (z) => add(mul(z[1], z[1]), neg(mul(z[0], z[2])))], [1, (z) => add(z[0], z[2])], [2, (z) => add(add(mul(z[0], z[0]), [-2, 0]), neg(z[1]))], [5, (z) => add(z[3], neg(mul(z[2], z[5])))]]) {
  const { roots, gens } = X.bills[k];
  assert(X.C.size(P(roots)) < 1e-9);
  for (const s of X.group(gens)) assert(X.C.size(P(s.map((i) => roots[i]))) < 1e-9, X.bills[k].name);
}
for (const x of X.bills[2].roots) close([-1 * -1, 3, -3, -4, 1, 1].reduceRight((s, a) => s * x[0] + a, 0), 0, 1e-9);
for (const z of X.bills[4].roots) assert(X.C.size(add(add(mul(mul(mul(z, z), mul(z, z)), z), neg(z)), [-1, 0])) < 1e-9);
// x^5 - x - 1: modulo 2 it is (x² + x + 1)(x³ + x² + 1), and it has no factor of degree 1 or 2 modulo 5
assert.deepEqual(times([1, 1, 1], [1, 0, 1, 1]).map((x) => x % 2), [1, 1, 0, 0, 0, 1]);
for (const x of range(5)) assert.notEqual((((x ** 5 - x - 1) % 5) + 5) % 5, 0);
for (const a of range(5)) for (const b of range(5)) {
  // remainder of x^5 - x - 1 on division by x² - ax - b
  let [u, v] = [0, 1];
  for (let k = 1; k < 5; k++) [u, v] = [(v * b) % 5, (u + v * a) % 5];
  assert(!((u + 4) % 5 === 0 && (v + 4) % 5 === 0));
}

// forming pairs takes away one factor 2
for (let n = 1n; n < 3000n; n++) { const k = X.twos(n); if (k) assert.equal(X.twos(X.pairs(n)), k - 1); }
assert.equal(X.pairs(6n), 15n);

// square roots of different numbers without a square factor
assert(Math.sqrt(10) + Math.sqrt(11) > Math.sqrt(5) + Math.sqrt(18));
assert.equal((Math.sqrt(10) + Math.sqrt(11)).toFixed(5).slice(0, 6), "6.4789"), assert.equal((Math.sqrt(5) + Math.sqrt(18)).toFixed(5).slice(0, 6), "6.4787");

// the list: each number is a root of its polynomial, no number twice, and the polynomials do not fall apart
{
  const all = X.list(8);
  for (const { at, f, size } of all) {
    const v = f.reduceRight((s, a) => add(mul(s, at), [a, 0]), [0, 0]);
    assert(X.C.size(v) < 1e-5, X.show(f));
    if (f.length === 3) { const D = f[1] ** 2 - 4 * f[2] * f[0]; assert(D < 0 || !Number.isInteger(Math.sqrt(D)), X.show(f)); }
    if (f.length > 2) for (let u = -8; u < 9; u++) for (let w = 1; w < 9; w++) assert(Math.abs(f.reduceRight((s, a) => (s * u) / w + a, 0)) > 1e-7, X.show(f));
    assert(f.length - 1 < size);
  }
  all.forEach((x, i) => all.slice(0, i).forEach((y) => assert(Math.hypot(x.at[0] - y.at[0], x.at[1] - y.at[1]) > 1e-5)));
}

// x^4 - 2ax² + c, numerically: which of c and c(a² - c) are squares
const square = (x) => x >= 0 && Number.isInteger(Math.sqrt(x));
assert.deepEqual([[2, 1], [2, 2], [1, -1]].map(([a, k]) => square(k) || square(k * (a * a - k))), [true, true, false]);

// cubes modulo a prime
for (const p of [2, 5, 7, 11, 13, 17, 19, 31, 37]) {
  const cubes = new Set(range(p - 1).map((i) => ((i + 1) ** 3) % p)), three = (p - 1) % 3 === 0;
  assert.equal(cubes.size, three ? (p - 1) / 3 : p - 1);
  if (three) for (let d = 1; d < p; d++) if (!cubes.has(d)) assert.equal(new Set([...cubes].flatMap((x) => [x, (x * d) % p, (x * d * d) % p])).size, p - 1);
}
assert.deepEqual([1, 2, 3, 4].map((x) => x ** 3 % 5), [1, 3, 2, 4]);
// words of the pieces at their first and last steps
for (let p = 1; p < 9; p++) assert(X.planWords(p, [-1, 1], true).startsWith("This root is negative") && X.planWords(p, [-1, 1], false).startsWith("One root is"));
assert(X.planWords(1, [3, 1]).includes("no real roots") && X.planWords(2, [1, 1]).includes("Both roots"));
console.log("adjoin: all numbers agree");
