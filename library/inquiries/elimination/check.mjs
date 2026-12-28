// Tests the numbers that the text of "One unknown less" states.
import assert from "node:assert/strict";
import * as X from "./math.js";
const near = (a, b, e = 1e-9) => assert(Math.abs(a - b) < e, `${a} is not ${b}`);
const isSquare = (n) => { const r = Math.round(Math.sqrt(n)); return r * r === n; };

// Make a square
let good = [];
for (let m = 1; m < 128; m++) { const c = X.seven.filter((_, i) => (m >> i) & 1); if (X.together(c).every((e) => e % 2 === 0)) good.push(c); }
assert.deepEqual(good, [[21, 22, 60, 77, 90]]);
assert.equal(21 * 22 * 60 * 77 * 90, 13860 ** 2);
assert.deepEqual([41, 42, 43].map((x) => (x * x) % 1649), [32, 115, 200]);
assert.equal((41 * 43) % 1649, 114), assert.equal((114 ** 2 - 80 ** 2) % 1649, 0), assert.equal(17 * 97, 1649);
assert(!isSquare(32 * 115) && !isSquare(115 * 200) && !isSquare(32 * 115 * 200) && ![32, 115, 200].some(isSquare));

// Rows: a way to the end, and the solution
let t = X.sheaves;
for (const [a, b, m] of [[0, 1, -1], [0, 2, -1], [0, 2, -1], [1, 2, -1], [2, 1, -1], [2, 1, -1], [2, 0, -1], [1, 0, -1], [1, 0, -1]]) t = X.addRow(t, a, b, m);
assert(X.finished(t)), assert.deepEqual(t.map((r) => r[3]), [2, 1, 3]);
for (const r of X.sheaves) assert.equal(2 * r[0] + r[1] + 3 * r[2], r[3]);
near((100 ** 3) / 3 / 1e5, 10 / 3, 1e-9), near(1e18 / 3 / 1e9 / 3.156e7, 10.56, 0.1);
/** The final form, with fractions as numbers modulo a large prime. */
const P = 10007, inv = (a) => { let r = 1, e = P - 2; for (a = ((a % P) + P) % P; e; e >>= 1, a = (a * a) % P) if (e & 1) r = (r * a) % P; return r; };
const final = (A) => { A = A.map((r) => r.map((x) => ((x % P) + P) % P)); let r = 0; const piv = []; for (let c = 0; c < A[0].length && r < A.length; c++) { const i = A.findIndex((q, j) => j >= r && q[c]); if (i < 0) continue; [A[r], A[i]] = [A[i], A[r]]; const v = inv(A[r][c]); A[r] = A[r].map((x) => (x * v) % P); A = A.map((q, j) => (j === r ? q : q.map((x, l) => (((x - q[c] * A[r][l]) % P) + P) % P))); piv.push(c); r++; } return { A, piv }; };
let seed = 5; const rnd = () => (seed = (seed * 48271) % 2147483647) / 2147483647, int = (a, b) => a + Math.floor(rnd() * (b - a + 1));
const rank = (A) => final(A).piv.length;
for (let k = 0; k < 60; k++) {
  const A = Array.from({ length: 3 }, () => Array.from({ length: 5 }, () => int(-1, 1)));
  let B = A; for (let i = 0; i < 9; i++) { const a = int(0, 2), b = (a + int(1, 2)) % 3; B = X.addRow(B, a, b, int(-3, 3)); }
  assert.deepEqual(final(A), final([B[2], B[0], B[1]]));
  assert.deepEqual(final(A).piv, [0, 1, 2, 3, 4].filter((c) => rank(A.map((r) => r.slice(0, c + 1))) > (c ? rank(A.map((r) => r.slice(0, c))) : 0)));
}

// Rain
near(X.square(60), 0.2888, 1e-4);
let ok = 0; for (let m = 0; m < 512; m++) { const r = [m & 7, (m >> 3) & 7, m >> 6]; let kept = []; for (const d of r) { const x = X.reduce(kept, d); if (x) kept.push(x); } if (kept.length === 3) ok++; }
near(ok / 512, X.square(3));
for (let k = 0; k <= 10; k++) { let p = 1; for (let i = 1; i <= 8; i++) p *= 1 - 2 ** -(k + i); assert(p > 1 - 2 ** -k); }
{ let s = 0; for (let i = 0; i < 4000; i++) s += X.film(rnd); near(s / 4000, X.average(8), 0.12); }

// New lines
let best = 99; const all = (a, r) => { if (!r.length) best = Math.min(best, X.fill(9, X.net.lines, a).fresh.length); r.forEach((v, i) => all([...a, v], r.filter((_, j) => j !== i))); };
all([], [...Array(9).keys()]); assert.equal(best, 5);
const wheel = [1, 2, 3, 4, 5, 6].map((i) => [0, i]);
assert.equal(X.fill(7, wheel, [0, 1, 2, 3, 4, 5, 6]).fresh.length, 15), assert.equal(X.fill(7, wheel, [1, 2, 3, 4, 5, 6, 0]).fresh.length, 0);
near((1000 * 999) / 2, 5e5, 1000);

// Shadows
assert.deepEqual(X.shadow(X.everyPair).map((x) => x + 0), [0, 4]);
for (let x = -3; x <= 9; x += 0.125) { const fits = Math.max(...X.below.map(([m, c]) => m * x + c)) <= Math.min(...X.above.map(([m, c]) => m * x + c)); assert.equal(fits, x >= 0 && x <= 4); }
for (const pair of X.everyPair) { const [a, b] = X.shadow([pair]); assert(!(a === 0 && b === 4)); }

// Towns
const perms = (l) => (l.length ? l.flatMap((v) => perms(l.filter((w) => w !== v)).map((p) => [v, ...p])) : [[]]);
for (const o of perms([1, 2, 3, 4])) { let r = X.start(); for (const k of o) r = X.leave(r, k).roads; assert.deepEqual([...r], [["0-5", 13]]); }
const words = (n) => { let c = 0; for (let m = 0; m < 2 ** n; m++) if (!(m & (m >> 1))) c++; return c; };
assert.deepEqual([0, 1, 2, 3, 4, 5].map(words), [1, 2, 3, 5, 8, 13]);

// Holes and rounding
for (let i = 0; i < 50; i++) { const [y, z, w] = [int(-5, 5), int(-5, 5), int(-5, 5)], a = -(y + z), b = y * z, c = -(y + w), d = y * w; assert.equal((d - b) ** 2 + a * (d - b) * (a - c) + b * (a - c) ** 2 + 0, 0); const T = rnd() * 4 - 2, x = T * T; near((T ** 3 - T) ** 2, x * (x - 1) ** 2, 1e-9); }
assert.deepEqual(X.machine(1e-4, 3, false), { m: 10000, a: -10000, b: -10000, x: 0, y: 1 });
assert.deepEqual(X.machine(1e-4, 3, true), { m: 1e-4, a: 1, b: 1, x: 1, y: 1 });

// Four problems
for (const [a, b, c, F] of [[3, 4, 5, 6], [13, 14, 15, 84], [5, 5, 6, 12]]) { assert.equal(16 * F * F, 4 * b * b * c * c - (b * b + c * c - a * a) ** 2); assert.equal(16 * F * F, (a + b + c) * (b + c - a) * (a - b + c) * (a + b - c)); }
const wait = (second) => { let s = 0; for (let i = 0; i < 40000; i++) { let last = -1; for (let n = 1; ; n++) { const h = rnd() < 0.5 ? 1 : 0; if (last === 1 && h === second) { s += n; break; } last = h; } } return s / 40000; };
near(wait(1), 6, 0.1), near(wait(0), 4, 0.1);
{ // 1 - BA for a row times a column: A = (2, 1), B = (1, 3) as a column, AB = 5, C = -1/4
  const A = [2, 1], B = [1, 3], C = -1 / 4, M = [0, 1].map((i) => [0, 1].map((j) => (i === j) - B[i] * A[j])), N = [0, 1].map((i) => [0, 1].map((j) => (i === j) + B[i] * C * A[j]));
  for (const i of [0, 1]) for (const j of [0, 1]) near(M[i][0] * N[0][j] + M[i][1] * N[1][j], i === j ? 1 : 0);
}
const rooks = (A, r = (i, j) => (i && j ? rank(A.slice(0, i).map((q) => q.slice(0, j))) : 0)) => A.map((q, i) => q.map((_, j) => r(i + 1, j + 1) - r(i, j + 1) - r(i + 1, j) + r(i, j)));
for (let k = 0; k < 60; k++) {
  const A = Array.from({ length: 4 }, () => Array.from({ length: 4 }, () => int(-1, 1))); if (rank(A) < 4) continue;
  let B = A.map((r) => r.map((x) => ((x % P) + P) % P));
  for (let i = 0; i < 4; i++) { const j = B[i].findIndex((x) => x), v = inv(B[i][j]); for (let l = j + 1; l < 4; l++) { const m = B[i][l] * v % P; B = B.map((q) => q.map((x, c) => (c === l ? (((x - m * q[j]) % P) + P) % P : x))); } for (let h = i + 1; h < 4; h++) { const m = B[h][j] * v % P; B[h] = B[h].map((x, c) => (((x - m * B[i][c]) % P) + P) % P); } }
  assert.deepEqual(B.map((r) => r.map((x) => (x ? 1 : 0))), rooks(A).map((r) => r.map((x) => x + 0)));
}
// Added tasks
for (let k = 0; k < 40; k++) { const l = Array.from({ length: 8 }, () => int(0, 31)); let c = 0; for (let m = 0; m < 256; m++) if (l.reduce((a, d, i) => ((m >> i) & 1 ? a ^ d : a), 0) === 0) c++; assert(Number.isInteger(Math.log2(c)) && c >= 8); }
assert.equal(2 ** 14 - 1, 16383);
for (const [a, f] of [[1, 3], [3, 4], [5, 5]]) { const g = a + 3; assert.equal(2 * a + 8 + 12, 8 + 4 + 2 * f + g), assert.equal(2 * a + 6, 2 * g); }
{ let h = 0; for (let i = 1; i <= 1000; i++) h += 1000 / i; near(h, 7485, 1); for (const n of [1, 5, 100, 1000]) assert(X.average(n) < n + 2); }
for (let n = 3; n <= 7; n++) { const loop = [...Array(n).keys()].map((i) => [i, (i + 1) % n]); for (const o of perms([...Array(n).keys()])) assert.equal(X.fill(n, loop, o).fresh.length, n - 3); }
{ const x = Math.SQRT2 + Math.cbrt(3); near((x ** 3 + 6 * x - 3) ** 2, 2 * (3 * x * x + 2) ** 2, 1e-9); }
for (let p = -4; p <= 4; p++) for (let q = -4; q <= 4; q++) { const D = p * p - 4 * q; assert.equal(D >= 0 && (-p + Math.sqrt(D)) / 2 > 1e-12, q < 0 || (p < 0 && D >= 0)); }
console.log("elimination: all numbers agree");
