// By numbers: what the pieces and the text say.
import assert from "node:assert/strict";
import * as X from "./math.js";
const near = (a, b, e = 1e-9) => assert(Math.abs(a - b) <= e, `${a} is not near ${b}`);
const sums = (s) => X.lines.map((l) => l.reduce((a, i) => a + s[i], 0));

// The square
for (const c of [[1, 0, 0], ...X.goals, [3, -2, 7]]) assert.equal(new Set(sums(X.mixed(...c))).size, 1);
const form = (e, a, b) => [e + a, e - a - b, e + b, e - a + b, e, e + a - b, e - b, e + a + b, e - a];
let eight = 0;
for (let a = -9; a <= 9; a++) for (let b = -9; b <= 9; b++) { const s = form(5, a, b); assert.deepEqual(new Set(sums(s)), new Set([15])); eight += [...s].sort((x, y) => x - y).join() === "1,2,3,4,5,6,7,8,9"; }
assert.equal(eight, 8);
const pr = (s) => X.lines.map((l) => l.reduce((a, i) => a * s[i], 1)), two = [2, 0.5, 1, 0.5, 1, 2, 1, 2, 0.5];
pr(two).forEach((v) => near(v, 1)); assert.deepEqual([...new Set(pr(two.map((v) => v + 1)))].sort(), [8, 9]);

// In disguise
near(X.rules.discount.of(0.2, 0.3), 0.44), near(X.rules.speed.of(0.5, 0.5), 0.8), near(X.rules.discount.of(0.2, 0.2), 0.36), near(X.rules.discount.of(0.2, -0.25), 0), near(X.rules.speed.of(1 / 3, 1 / 3), 0.6);
for (const r of Object.values(X.rules)) for (const x of [-0.7, 0.1, 0.45]) for (const y of [-0.6, 0.3, 0.8]) near(r.phi(r.of(x, y)), r.phi(x) + r.phi(y)), near(r.back(r.phi(x)), x), near(r.of(r.of(x, y), 0.2), r.of(x, r.of(y, 0.2)));

// Clocks: the group of n hours can be scaled exactly for primes. One field element 1 generates; look for k with 1 + ... + 1 (k times, k prime) = 0 for all hours.
for (let n = 2; n <= 16; n++) { const prime = [...Array(n).keys()].slice(2).every((d) => n % d); let ok = false; for (let p = 2; p <= n; p++) if ([...Array(p).keys()].slice(2).every((d) => p % d) && [...Array(n).keys()].every((a) => (p * a) % n === 0)) ok = true; assert.equal(ok, prime); for (let k = 1; k < 16; k++) assert.equal(X.visited(n, k).length, n / X.gcd(n, k)); }

// Knots: the count by elimination against all colourings
const D = Object.fromEntries(Object.entries(X.curves).map(([k, c]) => [k, X.drawing(c)]));
const all = (d, p) => { let n = 0; for (let m = 0; m < p ** d.m; m++) { const col = Array.from({ length: d.m }, (_, i) => Math.floor(m / p ** i) % p); if (X.good(d, col, p)) n++; } return n; };
assert.deepEqual([all(D.one, 3), all(D.two, 3), all(D.three, 3), all(D.three, 5), all(D.one, 5), all(D.two, 5)], [9, 3, 3, 25, 5, 5]);
for (let m = 0; m < 625; m++) { const col = [0, 1, 2, 3].map((i) => Math.floor(m / 5 ** i) % 5), k = new Set(col).size; if (X.good(D.three, col, 5)) assert(k === 1 || k === 4); }
for (const p of [3, 5, 7, 11, 13]) assert.deepEqual([X.free(X.drawing(X.ring(2, 5)), p), X.free(X.drawing(X.ring(2, 7)), p)], [p === 5 ? 2 : 1, p === 7 ? 2 : 1]);
{ // the determinant of the drawing that winds three times and five times is 1, so no prime sees it
  const d = X.drawing(X.ring(3, 5)); assert.equal(d.m, 10);
  const M = d.crossings.slice(1).map((c) => { const r = Array(d.m).fill(0); r[c.arcs[0]] += 2; r[c.arcs[1]]--; r[c.arcs[2]]--; return r.slice(1); });
  let det = 1; for (let i = 0; i < M.length; i++) { let k = i; M.forEach((r, j) => j > i && Math.abs(r[i]) > Math.abs(M[k][i]) && (k = j)); [M[i], M[k]] = [M[k], M[i]]; det *= M[i][i]; for (let j = i + 1; j < M.length; j++) { const f = M[j][i] / M[i][i]; M[j] = M[j].map((x, l) => x - f * M[i][l]); } }
  near(Math.abs(det), 1, 1e-6);
}
{ // k trefoils in one rope: arcs x, y, z, x' each, by all colourings, k = 1, 2, 3
  const ok = (x, y, z, w) => (x + y + z) % 3 === 0 && (w + y + z) % 3 === 0;
  for (const k of [1, 2, 3]) { let ways = [1, 1, 1].map((_, s) => [0, 1, 2].map((e) => +(s === e))); for (let i = 0; i < k; i++) ways = ways.map((w) => { const n = [0, 0, 0]; w.forEach((c, x) => { for (let y = 0; y < 3; y++) for (let z = 0; z < 3; z++) for (let e = 0; e < 3; e++) if (ok(x, y, z, e)) n[e] += c; }); return n; }); assert.equal(ways[0][0] + ways[1][1] + ways[2][2], 3 ** (k + 1)); }
}

// Circles
for (let i = 0; i < 200; i++) { const r = () => Math.random() * 9, c = [0, 1, 2].map(() => [r(), r(), 1 + r()]), [a, b, d] = [X.chord(c[0], c[1]), X.chord(c[1], c[2]), X.chord(c[2], c[0])], P = X.meet(a, b); if (!P || Math.hypot(...P) > 1e4) continue; near(X.value(c[0], P), X.value(c[2], P), 1e-4), near(d[0] * P[0] + d[1] * P[1], d[2], 1e-4); }
for (const [x, y] of [[1, 2], [1, -2]]) assert(x * x + y * y === 5 && x * x + y * y - 4 * x === 1 && x * x + y * y - 5 * x === 0);

// Lights: each can be matched on the sliders, and only the last one needs a minus sign
for (const l of X.lights) assert(X.near(l, l.map((v) => Math.round(v / 0.05) * 0.05)));
assert.deepEqual(X.lights.map((l) => l.some((v) => v < 0)), [false, false, true]);

// Room
for (const p of [2, 3, 5, 7]) { const d = X.directions(p); assert.equal(X.covered(d, p), p * p); for (let i = 0; i < d.length; i++) assert(X.covered(d.filter((_, j) => j !== i), p) < p * p); }
assert.equal((1000 * 999) / 2, 499500);

// Four problems
{ // corners of a magic square of four, from the space of all of them: check the combination of lines
  const c = Array(16).fill(0), add = (l, s) => l.forEach((i) => (c[i] += s)), row = (i) => [0, 1, 2, 3].map((j) => 4 * i + j), col = (j) => [0, 1, 2, 3].map((i) => 4 * i + j);
  add([0, 5, 10, 15], 1), add([3, 6, 9, 12], 1), add(row(0), 1), add(row(3), 1), add(col(1), -1), add(col(2), -1);
  assert.deepEqual(c, [2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 2]);
}
{ const d = [3, -1, 4, -1, -5, 2, -6, 5, -3, 5, -8, 5]; assert.equal(d.reduce((a, b) => a + b), 0); const y = [0]; for (let h = 0; h < 11; h++) y.push(y[h] - d[h]); const m = y.reduce((a, b) => a + b) / 12, z = y.map((v) => v - m), x = [z[0]]; for (let h = 1; h < 12; h++) x.push(x[h - 1] + z[h]); d.forEach((v, h) => near(2 * x[h] - x[(h + 11) % 12] - x[(h + 1) % 12], v)); }
assert.deepEqual([...new Set(sums(X.seven))], [541875]); assert.equal(X.seven.filter((v) => Number.isInteger(Math.sqrt(v))).length, 7);
console.log("adding-scaling: all numbers agree");
