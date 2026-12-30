// Tests by numbers of what the text and the pieces of "On the dots" say.
import assert from "node:assert/strict";
import * as X from "./math.js";
const { range, dot } = X, eq = assert.deepEqual, sq = (v) => dot(v, v);
const box = (r, k) => (k ? box(r, k - 1).flatMap((v) => range(2 * r + 1, -r).map((x) => [...v, x])) : [[]]);
const primes = range(400, 2).filter((p) => range(Math.floor(Math.sqrt(p)) - 1, 2).every((d) => p % d));
const odd3 = (n) => primes.some((p) => { let e = 0, m = n; while (m % p === 0) (m /= p), e++; return p % 4 === 3 && e % 2; });

// chapter 1: the areas up to 20, remainders, the factor 3
eq(range(20, 1).filter(X.twoSquares), [1, 2, 4, 5, 8, 9, 10, 13, 16, 17, 18, 20]);
for (const v of box(5, 2)) { const c = X.corners(v), n = sq(v); assert(n % 4 !== 3); if (n % 3 === 0) assert(v.every((x) => x % 3 === 0)); c.forEach((p, i) => assert.equal(sq(p.map((x, j) => x - c[(i + 1) % 4][j])), n)); }
for (let n = 1; n < 400; n++) assert.equal(X.twoSquares(n), !odd3(n));
eq([3, 6, 12, 15, 21, 24, 27].filter(X.twoSquares), []);

// chapter 2: a pattern survives the quarter turn exactly if p divides n² + 1, and then it is made of squares
for (let p = 1; p < 60; p++) {
  for (let n = 0; n < p; n++) {
    const all = box(6, 2).filter((d) => X.coloured(p, n, d)), stays = [[1, n], [0, p], ...all].every(([x, y]) => X.coloured(p, n, [-y, x]));
    assert.equal(stays, X.survives(p, n));
    if (stays) { const [a, b] = X.nearest(p, n); assert.equal(a * a + b * b, p); for (const [x, y] of all) assert((x * a + y * b) % p === 0 && (y * a - x * b) % p === 0); }
  }
  if (primes.includes(p)) assert.equal(range(p).some((n) => X.survives(p, n)), p % 4 !== 3);
}
eq(X.moduli.map((p) => range(p).filter((n) => X.survives(p, n))), [[], [2, 3], [3, 7], [], [5, 8], [4, 13]]);
{ const [a, b] = X.nearest(13, 5); eq([a, b], [3, 2]); }
for (const p of primes.filter((p) => p % 4 === 1)) { let n = 1; for (let k = 1; k <= (p - 1) / 2; k++) n = (n * k) % p; assert.equal((n * n + 1) % p, 0); }
for (const c of X.cells) for (const v of box(4, 2)) assert.equal(sq(X.on(c, v)), sq(c) * sq(v));
{ // the four positions with the area 65 can be reached, and no fifth exists
  const got = new Set(X.cells.flatMap((c) => box(7, 2).map((v) => X.on(c, v))).filter((e) => sq(e) === 65).map(X.position));
  assert.equal(got.size, 4), assert.equal(box(8, 2).filter((e) => sq(e) === 65).length, 16);
}

// chapter 3: squares in space, edges of cubes
const space = box(5, 3), cross = (u, v) => [u[1] * v[2] - u[2] * v[1], u[2] * v[0] - u[0] * v[2], u[0] * v[1] - u[1] * v[0]];
for (let n = 1; n <= 25; n++) {
  const E = space.filter((v) => sq(v) === n), P = E.flatMap((u) => E.filter((v) => dot(u, v) === 0).map((v) => [u, v]));
  assert.equal(P.length > 0, X.twoSquares(n), `${n}`);
  for (const [u, v] of P) { const w = cross(u, v); assert.equal(sq(w), n * n); range(3).forEach((i) => assert.equal(n * (u[i] ** 2 + v[i] ** 2) + w[i] ** 2, n * n)); }
  const third = P.some(([u, v]) => E.some((t) => dot(u, t) === 0 && dot(v, t) === 0));
  assert.equal(third, Number.isInteger(Math.sqrt(n)));
}
for (const c of X.crates) {
  const good = range(512).map((m) => c.sizes.map((r, i) => r.map((x, j) => ((m >> (3 * i + j)) & 1 ? -x : x)))).filter(X.cube);
  assert(good.length > 0 && good.every((A) => X.cube(A) === c.edge ** 2)), assert.equal(X.cube(c.sizes), 0);
  assert(X.saysCrate(good[0]).startsWith("All three"));
}
eq(X.cube([[1, 2, 2], [2, 1, -2], [2, -2, 1]]), 9);
for (const e of [2, 4, 8]) assert(box(e, 3).filter((v) => sq(v) === e * e).every((v) => v.filter(Boolean).length === 1));
const share = (hit, k, c) => box(0, 0) && range(c ** k).filter((m) => hit(range(k).map((i) => Math.floor(m / c ** i) % c))).length / c ** k;
const seen = new Set();
for (let p = 1; p < 7; p++) for (let q = 1; q < 7; q++) {
  const t = X.turnBy(p, q), [a, b, c] = t;
  seen.add(c), assert.equal(a * a + b * b, c * c), assert.equal(X.gcd(X.gcd(a, b), c), 1);
  if (c <= 61) assert.equal(share((v) => X.meets(t, v), 2, c) * c, 1);
  assert(c % 2 && primes.every((r) => c % r || r % 4 === 1));
}
assert(seen.has(13) && seen.has(25) && !seen.has(3));
const T = [[1, 2, 2], [2, 1, -2], [2, -2, 1]], image = (v) => T.map((r) => dot(r, v));
assert.equal(share((v) => image(v).every((x) => x % 3 === 0), 3, 3) * 3, 1);
for (const v of box(3, 3)) { const w = image(v); assert.equal(w.every((x) => X.mod(x, 3) === 0), X.mod(v[0] - v[1] - v[2], 3) === 0); assert.equal(w.every((x, i) => x === 3 * v[i]), v[0] === v[1] + v[2]); }
{ // copper: corners and middles of faces, that is, the dots with an even sum if the cube has the edge 2
  const f = box(4, 3).filter((v) => (v[0] + v[1] + v[2]) % 2 === 0);
  for (const v of f) { const w = image(v); if (w.every((x) => x % 3 === 0)) assert(Math.abs((w[0] + w[1] + w[2]) / 3) % 2 === 0); }
  const all = range(216).map((m) => [m % 6, Math.floor(m / 6) % 6, Math.floor(m / 36)]).filter((v) => (v[0] + v[1] + v[2]) % 2 === 0);
  eq([all.length, all.filter((v) => image(v).every((x) => X.mod(x, 3) === 0)).length], [108, 36]);
}

// chapter 4: four directions
const small = box(2, 4);
for (const v of small) {
  const m = sq(v), A = X.four(v), B = X.otherFour(v);
  assert(m === 0 || (X.cube(A) === m && X.cube(B) === m));
  const C = X.mul(A, X.flat(B)), D = X.inSpace(v);
  eq(C.map((r) => r.map((x) => x + 0)), [[m, 0, 0, 0], ...D.map((r) => [0, ...r])].map((r) => r.map((x) => x + 0)));
}
eq(X.four([1, 1, 1, 0]).map((r) => r.map((x) => x + 0)), [[1, 1, 1, 0], [-1, 1, 0, 1], [-1, 0, 1, -1], [0, -1, 1, 1]]);
eq(X.inSpace([1, 1, 1, 0]), [[1, 2, 2], [2, 1, -2], [-2, 2, -1]]);
{ // the signs can be found, and "cancels" is right for numbers too
  let good = 0;
  for (let m = 0; m < 4096; m++) { const S = [[1, 1, 1, 1], ...range(3).map((i) => range(4).map((j) => ((m >> (4 * i + j)) & 1 ? -1 : 1)))]; const ok = X.pairs(4).every(([i, j]) => X.cancels(S, i, j)), N = X.letters.map((r, i) => [...r].map((x, j) => S[i][j] * { a: 2, b: 3, c: 7, d: 19 }[x])); assert.equal(ok, X.cube(N) > 0); if (ok) good++; }
  assert(good > 0), assert(X.saysSigns(range(4).map(() => [1, 1, 1, 1])).startsWith("None of"));
}
for (const p of primes.filter((p) => p > 2 && p < 60)) {
  const [a, b] = box(p - 1, 2).find(([a, b]) => a >= 0 && b >= 0 && (a * a + b * b + 1) % p === 0);
  let best = Infinity;
  const r = Math.ceil(Math.sqrt(p));
  for (const v of box(r, 2)) for (const z of range(2 * r + 1, -r)) if (X.mod(z - a * v[0] - b * v[1], p) === 0) for (const w of range(2 * r + 1, -r)) if (X.mod(w - b * v[0] + a * v[1], p) === 0) { const n = sq([...v, z, w]); assert.equal(n % p, 0); if (n) best = Math.min(best, n); }
  assert.equal(best, p);
}
assert(Math.PI ** 2 / 8 > 1 && Math.PI / 2 > 1);
for (let m = 1; m <= 21; m++) { const E = box(m, 3).filter((v) => sq(v) === m * m && v.filter(Boolean).length > 1); assert.equal(E.some((u) => E.some((v) => dot(u, v) === 0)) || E.some((u) => u.filter(Boolean).length === 2), Math.log2(m) % 1 !== 0); }

// chapter 5: the exchange, for each choice of signs
for (const c of X.sixes) {
  assert.equal(X.cube(c.A), c.n), assert.equal(X.cube(X.four(c.H)), c.n);
  const test = (Y, i) => { // y₁² + … + y₆² = z₁² + … + n x₆² for the numbers that are still free
    for (const t of [[1, 2, 0, 1, 1, 3], [2, -1, 1, 0, 3, 1]]) {
      const y = Y.map((r) => r.reduce((s, x, j) => X.plus(s, X.times(x, X.F(j < i ? 0 : t[j]))), X.F(0)));
      const l = y.slice(i).reduce((s, x) => X.plus(s, X.times(x, x)), X.F(0)), r = range(6 - i, i).reduce((s, j) => s + t[j] ** 2 * (j < 4 ? 1 : c.n), 0);
      assert(X.same(l, X.F(r)), `${c.n} after ${i}`);
    }
  };
  let ends = 0;
  const walk = (Y, i) => { test(Y, i); if (i === 4) { const [a, b] = X.last(Y); ends++; return assert(X.same(X.plus(X.times(a, a), X.times(b, b)), X.F(c.n))); } let ways = 0; for (const s of [1, -1]) if (X.allowed(Y, i, s)) ways++, walk(X.exchange(Y, i, s), i + 1); assert(ways); };
  walk(X.begin(c), 0), assert(ends > 1);
}
assert(X.sixes[0].A.every((r, i) => r.every((x, j) => (i === j ? x === 0 : Math.abs(x) === 1))));

// chapter 6: weighing
const plans = (k) => range(3 ** (k * k)).map((m) => range(k).map((i) => range(k).map((j) => (Math.floor(m / 3 ** (k * i + j)) % 3) - 1)));
for (const k of [2, 3]) {
  let best = false;
  for (const A of plans(k)) { const v = X.variances(A); if (!v) continue; assert(v.every((x) => X.value(x) > 1 / k - 1e-12)); const all = v.every((x) => X.same(x, X.F(1, k))); assert.equal(all, X.cube(X.flat(A)) === k && A.flat().every(Boolean)); best ||= all; }
  assert.equal(best, k === 2);
  if (k === 3) assert.equal(Math.min(...plans(3).map(X.variances).filter(Boolean).map((v) => Math.max(...v.map(X.value)))), 0.5);
}
const two = [[1, 1], [1, -1]], twice = (A) => [...A.map((r) => [...r, ...r]), ...A.map((r) => [...r, ...r.map((x) => -x)])];
assert.equal(X.cube(twice(two)), 4), assert.equal(X.cube(twice(twice(two))), 8), assert(X.variances(twice(two)).every((x) => X.same(x, X.F(1, 4))));
for (const k of [3, 5, 6, 7, 9, 10]) assert(!range(2 ** (k - 1)).some((m) => { const s = range(k).map((i) => ((m >> i) & 1 ? -1 : 1)); return range(2 ** (k - 1)).some((l) => { const t = range(k).map((i) => ((l >> i) & 1 ? -1 : 1)); return s.reduce((a, b) => a + b, 0) === 0 && t.reduce((a, b) => a + b, 0) === 0 && dot(s, t) === 0; }); }), `${k}`);
eq([3, 5, 6, 7, 10].map(X.twoSquares), [false, true, false, false, true]);

// chapter 7: the pack with seven cards, and the numbers of cards
{
  const pack = range(7).map((i) => range(7).map((j) => ([0, 1, 3].includes(X.mod(j - i, 7)) ? 1 : 0))), x = [1, 2, 5, 3, 8, 13, 4], w = x.reduce((a, b) => a + b);
  pack.forEach((r, i) => pack.forEach((s, j) => assert.equal(dot(r, s), i === j ? 3 : 1)));
  assert.equal(pack.reduce((s, r) => s + dot(r, x) ** 2, 0), 2 * sq(x) + w * w);
}
{ // the pack in the piece has exactly one end
  const rows = range(128).map((m) => range(7).map((j) => (m >> j) & 1)).filter((r) => dot(r, r) === 3 && X.ready.every((s) => dot(r, s) === 1)), ends = rows.flatMap((a) => rows.flatMap((b) => rows.map((c) => [...X.ready, a, b, c]))).filter(X.isPack);
  assert.equal(ends.length, 6), assert(X.saysPack(ends[0]).startsWith("The pack is complete")), assert(ends.every((A) => X.isPack(X.flat(A))));
}
eq([2, 7, 6, 12].map((n) => n * n + n + 1), [7, 57, 43, 157]);

// chapter 8
eq([...new Set(box(4, 2).map(([x, y]) => x * x + x * y + y * y))].filter((n) => n && n <= 13).sort((a, b) => a - b), [1, 3, 4, 7, 9, 12, 13]);
{ // five steps of the length √3 in six directions: four at most
  const E = box(1, 6).filter((v) => sq(v) === 3 && v.find(Boolean) > 0), grow = (L, from) => (L.length === 5 ? 5 : from.reduce((m, v, i) => Math.max(m, grow([...L, v], from.slice(i + 1).filter((w) => dot(v, w) === 0))), L.length));
  assert.equal(grow([], E), 4);
}
for (const k of [22, 34]) assert(!X.twoSquares(k - 1));
console.log("sums-squares: all as the text says");
