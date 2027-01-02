// By numbers: what the pieces and the text say.
import assert from "node:assert/strict";
import * as X from "./math.js";
const R = (n) => Array.from({ length: n }, (_, i) => i), eq = assert.equal, same = assert.deepEqual, rnd = (n) => Math.floor(Math.random() * n), sum = (l) => l.reduce((a, b) => a + b, 0);
const rank = (M, P = 1000003) => { M = M.map((r) => r.map((v) => ((v % P) + P) % P)); const inv = (a) => { let r = 1n, b = BigInt(a), e = BigInt(P - 2), p = BigInt(P); while (e) { if (e & 1n) r = (r * b) % p; b = (b * b) % p; e >>= 1n; } return Number(r); }; let k = 0; for (let c = 0; c < (M[0]?.length ?? 0); c++) { const i = M.findIndex((r, i) => i >= k && r[c]); if (i < 0) continue; [M[i], M[k]] = [M[k], M[i]]; const v = inv(M[k][c]); M[k] = M[k].map((x) => (x * v) % P); M.forEach((r, j) => { if (j !== k && r[c]) { const f = r[c]; M[j] = r.map((x, l) => (((x - f * M[k][l]) % P) + P) % P); } }); k++; } return k; };
// receipt
eq(sum(X.OLD[0]), sum(X.OLD[1]));
for (let m = 1; m < 5; m++) for (let n = 1; n < 5; n++) {
  const M = [...R(m).map((a) => R(m * n).map((v) => +(Math.floor(v / n) === a))), ...R(n).map((b) => R(m * n).map((v) => +(v % n === b)))];
  eq(rank(M), m + n - 1);
  for (let p = 1; p < 4; p++) { const N = m * n * p, at = (v) => [Math.floor(v / (n * p)), Math.floor(v / p) % n, v % p], F = []; for (const [a, b, s, t] of [[0, 1, m, n], [1, 2, n, p], [0, 2, m, p]]) for (const u of R(s)) for (const w of R(t)) F.push(R(N).map((v) => +(at(v)[a] === u && at(v)[b] === w))); eq(N - rank(F), (m - 1) * (n - 1) * (p - 1)); eq(rank(F), m * n + n * p + m * p - m - n - p + 1); }
}
// the trick with the cards
for (let t = 0; t < 50; t++) { const c = R(6).map(() => R(6).map(() => 0)); for (const i of R(5)) for (const j of R(5)) c[i][j] = rnd(2); for (const i of R(5)) c[i][5] = sum(c[i]) % 2; for (const j of R(6)) c[5][j] = sum(R(5).map((i) => c[i][j])) % 2; const [a, b] = [rnd(6), rnd(6)]; c[a][b] ^= 1; const [r, k] = X.edge(c); same(R(6).filter((i) => r[i] % 2), [a]); same(R(6).filter((j) => k[j] % 2), [b]); }
// block
for (let a = -4; a < 6; a++) { same(X.faces(X.friends(a)), X.WANTED); assert(X.friends(a).some((v) => v < 0)); }
{ let n = 0; for (let v = 0; v < 5 ** 8; v++) { let w = v; const x = R(8).map(() => { const d = (w % 5) - 2; w = (w - (w % 5)) / 5; return d; }); if (x[0] + x[1] !== 1 || x[2] + x[3] !== 0) continue; if (String(X.faces(x)) === String(X.WANTED)) { n++; same(x, X.friends(x[0])); } } assert(n >= 3); }
// gears, three gears, a lock
for (let m = 1; m < 13; m++) for (let n = 1; n < 13; n++) { const d = X.gcd(m, n), S = X.pairs(m, n, m * n); eq(S.size, (m * n) / d); for (const a of R(m)) for (const b of R(n)) eq(S.has(`${a} ${b}`), (a - b) % d === 0); }
for (const [a, b, c] of [[12, 18, 10], [4, 6, 9], [6, 10, 15], [8, 12, 2]]) { const S = new Set(R(a * b * c).map((N) => [N % a, N % b, N % c].join())); let k = 0; for (const x of R(a)) for (const y of R(b)) for (const z of R(c)) { const ok = (x - y) % X.gcd(a, b) === 0 && (x - z) % X.gcd(a, c) === 0 && (y - z) % X.gcd(b, c) === 0; k += ok; eq(ok, S.has([x, y, z].join())); } if (a === 12) eq(k, 180); }
// rules
for (let t = 0; t < 100; t++) { const r = R(3).map(() => rnd(9)), c = R(3).map(() => rnd(9)); r[2] += 9 + sum(c) - sum(r) > 0 ? 0 : 0; const d = sum(r) - sum(c); d > 0 ? (c[2] += d) : (r[2] -= d); if (!sum(r)) continue; X.RULES.forEach(([, f], i) => { const E = X.edge(f(r, c)); E[0].forEach((v, k) => assert(Math.abs(v - r[k]) < 1e-9)); E[1].forEach((v, k) => assert(Math.abs(v - c[k]) < 1e-9)); if (i > 1) f(X.swap(r), c).flat().forEach((v, k) => assert(Math.abs(v - X.swap(f(r, c)).flat()[k]) < 1e-9)); if (i === 1 || i === 3) assert(f(r, c).flat().every((v) => v >= 0)); }); }
// nine points: all triples of lines, and the exact row in every degree
const L = [...new Map(R(9).flatMap((a) => R(9).filter((b) => b > a).map((b) => [String(X.name(a, b)), X.name(a, b)]))).values()], hit = new Set();
for (const a of L) for (const b of L) for (const c of L) hit.add(X.caught([a, b, c]).length);
assert(!hit.has(8) && hit.has(9) && hit.has(7)); eq(L.length, 20);
const dimP = (d) => (d < 0 ? 0 : ((d + 1) * (d + 2)) / 2), rk = (d) => rank(X.NINE.map(([x, y]) => R(d + 1).flatMap((a) => R(d + 1 - a).map((b) => x ** a * y ** b))));
eq(rk(3), 8); for (let d = 4; d < 9; d++) { eq(rk(d), 9); eq(dimP(d - 6) - 2 * dimP(d - 3) + dimP(d) - 9, 0); }
for (const a of R(4)) for (const b of R(4 - a)) eq(sum(X.NINE.map(([x, y]) => [1, -2, 1][x] * [1, -2, 1][y] * x ** a * y ** b)), 0);
// rooms: counted by pieces, and as a matrix
for (let t = 0; t < 600; t++) { const k = R(1 + rnd(8)).map(() => rnd(4)), n = k.length, M = k.map((v, i) => R(n + 1).map((j) => (j === i + 1 ? X.LINKS[v][0] : j === i ? -X.LINKS[v][1] : 0))), r = rank(M), [f, c] = X.count(k); eq(f, n + 1 - r); eq(c, n - r); eq(f - c, 1); }
// composites
for (let t = 0; t < 300; t++) { const [u, n, w] = [1 + rnd(4), 1 + rnd(4), 1 + rnd(4)], A = R(n).map(() => R(u).map(() => rnd(2))), C = R(w).map(() => R(n).map(() => rnd(2))), CA = C.map((r) => R(u).map((j) => sum(r.map((v, i) => v * A[i][j])))), a = rank(A), c = rank(C), ca = rank(CA); assert(ca >= a + c - n); eq(u - a - (u - ca) + (n - c) - (n - a) + (w - ca) - (w - c), 0); }
// magic squares
for (let n = 3; n < 7; n++) { const F = R(n * n), at = (v) => [Math.floor(v / n), v % n], S = [...R(n).map((i) => F.map((v) => +(at(v)[0] === i))), ...R(n).map((j) => F.map((v) => +(at(v)[1] === j))), F.map((v) => +(at(v)[0] === at(v)[1])), F.map((v) => +(at(v)[0] + at(v)[1] === n - 1))]; eq(n * n - rank(S.slice(1).map((r) => r.map((v, i) => v - S[0][i]))), n * n - 2 * n); }
console.log("sequences: all right");
