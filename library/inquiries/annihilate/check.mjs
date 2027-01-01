// By numbers: what the pieces and the text say.
import assert from "node:assert/strict";
import * as X from "./math.js";
const near = (a, b, e = 1e-9) => assert(Math.abs(a - b) <= e, `${a} is not near ${b}`);
const rnd = (n, r = 3) => Array.from({ length: n }, () => Array.from({ length: n }, () => Math.floor(Math.random() * (2 * r + 1)) - r));
const one = (n) => X.zero(n).map((r, i) => r.map((_, j) => +(i === j)));
const tr = (A) => A.reduce((s, r, i) => s + r[i], 0), pow = (A, m) => { let P = one(A.length); while (m--) P = X.times(P, A); return P; };

// The knight
const a = X.counts(12);
assert.deepEqual(a.slice(0, 8), [10, 20, 46, 104, 240, 544, 1256, 2848]);
for (let m = 5; m < 12; m++) assert.equal(a[m], 6 * a[m - 2] - 4 * a[m - 4]);
assert.equal(a[4], 6 * a[2] - 4 * 9); assert.deepEqual(X.jumps(1), [6, 8]); assert.deepEqual(X.jumps(5), []);
{ let v = Object.fromEntries(X.keys.map((k) => [k, 1])); const two = [], four = []; for (let i = 0; i < 5; i++) { two.push(v[2]), four.push(v[4]); v = Object.fromEntries(X.keys.map((k) => [k, X.jumps(k).reduce((s, l) => s + v[l], 0)])); } assert.deepEqual([two, four], [[1, 2, 4, 10, 20], [1, 3, 6, 16, 32]]); }

// Listening: the shortest rule against all rules, for all lists of eight signs
const fits = (s, L, c) => s.every((x, m) => m < L || c.reduce((t, y, i) => t ^ (y & s[m - 1 - i]), 0) === x);
const lengths = Array(9).fill(0);
for (let q = 0; q < 256; q++) {
  const s = Array.from({ length: 8 }, (_, i) => (q >> i) & 1), r = X.shortest(s); let L = 0, n = 0;
  for (; ; L++) { n = 0; for (let w = 0; w < 1 << L; w++) if (fits(s, L, Array.from({ length: L }, (_, i) => (w >> i) & 1))) n++; if (n) break; }
  assert.equal(r.L, L), assert.equal(n === 1, 2 * L <= 8), assert(fits([...s, ...X.goOn(s, r, 6)], L, r.c.slice(1))); lengths[L]++;
}
assert.equal(lengths[8], 1); assert(X.shortest([0, 0, 0, 0, 0, 0, 0, 1]).L === 8);
near(lengths.reduce((t, x, i) => t + x * i, 0) / 256, 4.2, 0.1);
{ // twenty boxes
  let s = 1, n = 0; do { const x = (s ^ (s >> 3)) & 1; s = (s >> 1) | (x << 19); n++; } while (s !== 1); assert.equal(n, 1048575); }

// Walks and loops
const loopsum = (A) => { // all sets of disjoint loops, by the points
  const n = A.length, c = Array(n + 1).fill(0);
  const go = (p, map, used) => { if (p === n) { let w = 1, k = 0, seen = new Set(), s = 0; map.forEach((q, i) => { if (q >= 0) (w *= A[i][q]), k++; }); map.forEach((q, i) => { if (q < 0 || seen.has(i)) return; s++; for (let j = i; !seen.has(j); j = map[j]) seen.add(j); }); c[k] += (s % 2 ? -1 : 1) * w; return; } go(p + 1, [...map, -1], used); for (let q = 0; q < n; q++) if (!used.has(q)) go(p + 1, [...map, q], new Set([...used, q])); };
  const all = (map) => map.every((q) => q < 0 || map[q] >= 0);
  const go2 = (p, map, used) => { if (p === n) { if (all(map)) go(n, map, used); return; } go2(p + 1, [...map, -1], used); for (let q = 0; q < n; q++) if (!used.has(q)) go2(p + 1, [...map, q], new Set([...used, q])); };
  go2(0, [], new Set()); return c; };
for (let t = 0; t < 30; t++) for (const n of [1, 2, 3, 4]) {
  const A = rnd(n), c = loopsum(A); let Z = X.zero(n); c.forEach((x, k) => (Z = X.plus(Z, pow(A, n - k), x))); assert(Z.flat().every((x) => x === 0));
  for (let m = 1; m <= n + 2; m++) { let s = m * (c[m] || 0); for (let k = 0; k < m; k++) s += (c[k] || 0) * tr(pow(A, m - k)); assert.equal(s, 0); }
}
// the exchange on every pair for nets with 3 and 4 points: its own inverse, same arrows, one loop more or less
for (const n of [3, 4]) { let pairs = 0;
  const sets = []; const grow = (free, loops) => { sets.push(loops); if (!free.length) return; free.forEach((p, k) => { const rest = free.slice(k + 1), first = p; const ext = (l, r) => { grow(r.filter((q) => q > first), [...loops, l]); r.forEach((q) => ext([...l, q], r.filter((z) => z !== q))); }; ext([p], rest); }); };
  grow([...Array(n).keys()], []);
  for (const loops of sets) { const k = loops.flat().length, walks = (l) => (l.length === n - k + 1 ? [l] : [...Array(n).keys()].flatMap((q) => walks([...l, q]))); for (let i = 0; i < n; i++) for (const walk of walks([i])) { pairs++; const p = { n, walk, loops }, q = X.exchange(p), b = X.exchange(q); const norm = (z) => JSON.stringify([z.walk, z.loops.map((l) => { const m = l.indexOf(Math.min(...l)); return [...l.slice(m), ...l.slice(0, m)]; }).sort()]); assert.equal(norm(b), norm(p)); assert.deepEqual(X.arrows(q).map(String).sort(), X.arrows(p).map(String).sort()); assert.equal(Math.abs(q.loops.length - loops.length), 1); assert(q.walk[0] === walk[0] && q.walk.at(-1) === walk.at(-1)); } } assert(pairs > 100); }
for (const net of X.nets) { assert.equal(net.walk.length - 1 + net.loops.flat().length, net.n); assert(X.happens(net).at === X.happens(X.exchange(net)).at); }
{ // the nine keys
  const k9 = X.keys.filter((k) => k !== 5), A = k9.map((i) => k9.map((j) => +X.jumps(i).includes(j))), c = [1]; for (let m = 1; m <= 9; m++) { let s = 0; for (let k = 0; k < m; k++) s += c[k] * tr(pow(A, m - k)); c.push(-s / m || 0); }
  const f = [1, 0, -6, 0, 4], g = [1, 0, -4, 0, 4, 0], p = Array(10).fill(0); f.forEach((x, i) => g.forEach((y, j) => (p[i + j] += x * y))); assert.deepEqual(c.map((x) => x + 0), p.map((x) => x + 0)); assert.equal(c[2], -10); assert.equal(tr(pow(A, 2)), 20); }

// The cube
for (let t = 0; t < 50; t++) { const v = rnd(6)[0], a1 = X.stepCube(v), b = X.stepCube(a1), c = X.stepCube(b), S = v.reduce((x, y) => x + y), [p, q, r] = X.partsCube(v); for (let i = 0; i < 6; i++) { near(c[i], (a1[i] + b[i]) / 2), near((a1[i] + 2 * b[i]) / 3, S / 6), near(p[i] + q[i] + r[i], v[i]), near(X.stepCube(p)[i], p[i]), near(X.stepCube(q)[i], 0), near(X.stepCube(r)[i], -r[i] / 2), near(r[i], r[X.opposite[i]]), near(q[i], -q[X.opposite[i]]); } }
assert(Math.floor(-Math.log10(0.5) * 1000) === 301);

// All orders: the quick way against all permutations with their signs, and where it vanishes
const perms = (l) => (l.length < 2 ? [[l, 1]] : l.flatMap((x, i) => perms(l.filter((_, j) => j !== i)).map(([p, s]) => [[x, ...p], i % 2 ? -s : s])));
for (const n of [1, 2, 3]) for (let k = 2; k <= 6; k++) { let zero = true; for (let t = 0; t < 12; t++) { const T = Array.from({ length: k }, () => rnd(n, 2)), Z = X.allOrders(T); if (k < 6 && t < 2) { let W = X.zero(n); for (const [p, s] of perms([...Array(k).keys()])) W = X.plus(W, p.map((i) => T[i]).reduce(X.times), s); assert.deepEqual(Z.map((r) => r.map((x) => x + 0)), W.map((r) => r.map((x) => x + 0))); } if (Z.flat().some((x) => x)) zero = false; } assert.equal(zero, k >= 2 * n, `${n} rows, ${k} tables`); }
for (const n of [1, 2, 3, 4]) { const E = (i, j) => X.zero(n).map((r, a) => r.map((_, b) => +(a === i && b === j))), l = []; for (let i = 0; i < n; i++) { l.push(E(i, i)); if (i < n - 1) l.push(E(i, i + 1)); } assert.equal(l.length, 2 * n - 1); assert.deepEqual(X.allOrders(l), E(0, n - 1)); }
for (let t = 0; t < 30; t++) { const [A, B, C] = [rnd(2), rnd(2), rnd(2)], Q = pow(X.plus(X.times(A, B), X.times(B, A), -1), 2); assert.deepEqual(X.times(Q, C), X.times(C, Q)); }

// A zero below each place
for (let t = 0; t < 20; t++) { const e = rnd(4, 5)[0], a = X.fill(e), r = X.rows(a, 4); [0, 1, 2, 3].forEach((k) => (assert.equal(r[k + 1][k], 0), assert.equal(a[2 * k], e[k]))); }

// The problems
{ const d = [1, 0, 3]; const M = (w) => { const N = 1 << w, m = Array.from({ length: N }, () => Array(N).fill(0)); for (let p = 0; p < N; p++) { const go = (r, q) => { if (r === w) return void m[p][q]++; if ((p >> r) & 1) return go(r + 1, q); go(r + 1, q | (1 << r)); if (r + 1 < w && !((p >> (r + 1)) & 1)) go(r + 2, q); }; go(0, 0); } return m; };
  const f = (w, m) => pow(M(w), m)[0][0]; assert.deepEqual([0, 2, 4, 6, 8].map((m) => f(3, m)), [1, 3, 11, 41, 153]); assert.equal(f(3, 5), 0); assert.equal(f(8, 8), 12988816); }
for (let t = 0; t < 20; t++) { const u = rnd(3)[0], v = rnd(3)[1], A = u.map((x) => v.map((y) => x * y)), s = tr(A); if (s === -1) continue; const I = one(3), P = X.times(X.plus(I, A), X.plus(I, A, -1 / (1 + s))); P.flat().forEach((x, i) => near(x, I.flat()[i])); }
{ const f = (x) => 1 - 1 / x; for (const x of [2, -3, 0.3]) near(f(f(x)), 1 / (1 - x)), near(f(f(f(x))), x); }
