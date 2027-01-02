// By numbers: what the pieces and the text say.
import assert from "node:assert/strict";
import * as X from "./math.js";
const eq = assert.deepEqual, upto = (n) => Array.from({ length: n }, (_, i) => i + 1);

// the mattress and the seat
for (const [kind, best] of [["mattress", 2], ["seat", 4]]) {
  const runs = X.things[kind].moves.map(([, m]) => { let x = 0; const s = new Set(); do s.add(x), (x = X.things[kind].go(x, m)); while (x); return s.size; });
  eq(Math.max(...runs), best);
}
// calm numbers, against Euler's function and the table of Conway, Dietrich and O'Brien
const gcd = (a, b) => (b ? gcd(b, a % b) : a), phi = (n) => upto(n).filter((k) => gcd(k, n) === 1).length;
for (const n of upto(400)) eq(!X.spoil(n), gcd(n, phi(n)) === 1);
const calm = (n) => !X.spoil(n);
eq(upto(100).filter(calm).length, 37), eq(upto(2047).filter(calm).length, 656);
eq(upto(99).filter((n) => n % 3 === 0 && calm(n)), [3, 15, 33, 51, 69, 87]);
eq(upto(2000).filter((n) => n % 2 === 0 && calm(n)), [2]);
assert(calm(1105) && !calm(1155) && calm(15) && calm(255) && !calm(165) && !calm(1023));
{
  const N = 1e8, M = 1e6; // a sample of the numbers up to a hundred million
  let c = 0;
  for (let k = 0; k < 4000; k++) {
    const f = [], n0 = 1 + Math.floor(Math.random() * N);
    let n = n0;
    for (let p = 2; p * p <= n; p++) while (n % p === 0) f.push(p), (n /= p);
    if (n > 1) f.push(n);
    if (new Set(f).size === f.length && !f.some((p) => f.some((q) => (q - 1) % p === 0))) c++;
  }
  assert(c / 4000 > 0.24 && c / 4000 < 0.33, `${c / 4000}`);
  const L = Math.log(M * Math.LN10);
  assert(Math.abs(0.5615 / Math.log(Math.log(M * Math.LN10)) - 0.209) < 0.002 && L > 14);
}
// the rings
for (const [q, good] of [[5, [1]], [7, [1, 2, 4]], [11, [1]], [13, [1, 3, 9]]]) eq(upto(q - 1).filter((t) => X.power(t, 3, q) === 1), good);
{
  const T = [], el = (x) => [Math.floor(x / 7), x % 7]; // x ↦ 2ʲx + k
  for (let x = 0; x < 21; x++) T.push(Array.from({ length: 21 }, (_, y) => { const [i, k] = el(x), [j, l] = el(y); return 7 * ((i + j) % 3) + ((2 ** i * l + k) % 7); }));
  assert(X.isGroup(T) && !X.commutes(T)), eq(X.profile(T).split(" ").filter((o) => o === "3").length, 14);
}
// the clubs
{
  const all = [];
  for (let a = 0; a < 7; a++) for (let b = 0; b < a; b++) for (let c = 0; c < b; c++) all.push([a, b, c]);
  const good = all.filter((c) => X.distances(c, 7).every((d) => d === 1)), shift = (c) => upto(7).map((k) => c.map((x) => (x + k) % 7).sort().join("")).sort();
  eq([all.length, good.length], [35, 14]);
  eq(good.map((c) => [...c].sort().join("")).sort(), [...shift([1, 2, 4]), ...shift([6, 5, 3])].sort());
  eq(X.distances([1, 2, 3], 7).slice(0, 3), [2, 1, 0]);
}
// half a clock: the law, the squares, and the kinds
for (let m = 2; m <= 9; m++) for (let t = 0; t < m; t++) for (let c = 0; c < m; c++) {
  const T = X.half(m, t, c);
  eq(X.isGroup(T), X.halfWorks(m, t, c));
  if (X.halfWorks(m, t, c)) for (let k = 0; k < m; k++) eq(T[k + m][k + m], (k + t * k + c) % m);
}
const kinds = (m) => { const s = new Set(); for (let t = 0; t < m; t++) for (let c = 0; c < m; c++) if (X.halfWorks(m, t, c)) s.add(X.KINDS[X.profile(X.half(m, t, c))]); return [...s].sort(); };
eq(kinds(4), ["$D_4$", "$Q_8$", "$Z_4 \\times Z_2$", "$Z_8$"]), eq(kinds(6), ["$D_6$", "$Q_{12}$", "$Z_6 \\times Z_2$", "$Z_{12}$"]);
// the five boxes, their squares
X.EIGHT.forEach((T, i) => {
  assert(X.isGroup(T));
  const N = X.rename(T, [3, 0, 7, 1, 5, 2, 6, 4]), e = X.one(N);
  eq(X.profile(N), Object.keys(X.KINDS)[i]);
  eq(N.filter((r, x) => r[x] === e).length, [2, 4, 8, 6, 2][i]);
  eq(new Set(N.map((r, x) => r[x])).size, [4, 2, 1, 2, 2][i]);
});
// the tetrahedron: the even shuffles of four, and it is the only half
{
  const P = [];
  const go = (p) => (p.length === 4 ? P.push(p) : [0, 1, 2, 3].forEach((x) => p.includes(x) || go([...p, x])));
  go([]);
  const mul = (a, b) => b.map((x) => a[x]), at = (p) => P.findIndex((q) => q.join() === p.join());
  const three = P.filter((p) => p.join() !== "0,1,2,3" && mul(p, mul(p, p)).join() === "0,1,2,3");
  eq(three.length, 8);
  const H = new Set([at([0, 1, 2, 3])]);
  for (let n = 0; n !== H.size; ) (n = H.size), [...H].forEach((h) => three.forEach((c) => H.add(at(mul(P[h], c)))));
  const L = [...H], T = L.map((x) => L.map((y) => L.indexOf(at(mul(P[x], P[y])))));
  eq(X.KINDS[X.profile(T)], "the tetrahedron");
}
// carrying
{
  const full = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], near = full.map((x) => x - 4), u = (x, y) => (x + y >= 10 ? 1 : 0);
  let a = 0, b = 0;
  for (const x of full) for (const y of full) a += u(x, y);
  for (const x of near) for (const y of near) b += x + y > 5 || x + y < -4;
  eq([a, b], [45, 25]);
  for (const x of full) for (const y of full) for (const z of full) {
    const n = Math.floor((x + y + z) / 10);
    eq([u(x, y) + u((x + y) % 10, z), u(y, z) + u(x, (y + z) % 10)], [n, n]);
  }
}
// switches and lamps: every rule is good; the eight rules; sixteen
{
  const kind = (p, q, c) => X.KINDS[X.profile(X.lamps(2, 1, (i, j) => (i !== j ? c : i ? q : p)))], all = {};
  for (let k = 0; k < 8; k++) (all[kind(k & 1, (k >> 1) & 1, k >> 2)] ??= []).push(k);
  eq(Object.fromEntries(Object.entries(all).map(([a, b]) => [a, b.length])), { "$Z_2 \\times Z_2 \\times Z_2$": 1, "$Z_4 \\times Z_2$": 3, "$D_4$": 3, "$Q_8$": 1 });
  // the kinds for few switches: rules up to new switches and new lamps, full ones only
  const orbits = (r, s) => {
    const pairs = [];
    for (let i = 0; i < r; i++) for (let j = i; j < r; j++) pairs.push([i, j]);
    const seen = new Set(), key = (T) => { const e = X.one(T), o = X.orders(T), c = T.map((row, x) => row.filter((z, y) => z === T[y][x]).length), root = T.map(() => 0); T.forEach((row, x) => root[row[x]]++); return T.map((_, x) => [o[x], c[x], root[x], c.reduce((n, _, y) => n + (T[y][y] === x ? c[y] : 0), 0), x === e].join()).sort().join(" "); };
    for (let k = 0; k < 2 ** (s * pairs.length); k++) {
      const rule = pairs.map((_, i) => (k >> (s * i)) & (2 ** s - 1)), span = new Set([0]);
      for (const p of rule) for (const x of [...span]) span.add(x ^ p);
      if (span.size < 2 ** s) continue;
      const T = X.lamps(r, s, (i, j) => rule[pairs.findIndex(([a, b]) => a === i && b === j)]);
      if (k % 37 === 0) assert(X.isGroup(T));
      seen.add(key(T));
    }
    return seen.size;
  };
  eq([orbits(2, 1), orbits(3, 1), orbits(2, 2)], [3, 4, 3]);
  // pressing agrees with the product
  for (let k = 0; k < 200; k++) {
    const R = upto(9).map(() => Math.floor(Math.random() * 4)), at = (i, j) => R[3 * i + j], c = X.carry(3, at);
    const v = Math.floor(Math.random() * 8), v2 = Math.floor(Math.random() * 8);
    let s = v, w = 0;
    for (let i = 0; i < 3; i++) if ((v2 >> i) & 1) (w ^= c(s, 1 << i)), (s ^= 1 << i);
    eq([s, w], [v ^ v2, c(v, v2)]);
  }
}
// forty-seven billion
{
  const c = X.count(6, 4), six = 63n * 62n * 60n * 56n * 48n * 32n, four = 15n * 14n * 12n * 8n;
  eq(c.all, 2n ** 84n), eq(String(c.all), "19342813113834066795298816");
  eq([six, four, six * four, c.called], [20158709760n, 20160n, 406399588761600n, 406399588761600n]);
  assert(c.least > 47595212000n && Number(c.least) / 49487367289 > 0.96 && 49487367289 / (49487367289 + 423171191) > 0.99 && Number(c.least) / (49487367289 + 423171191) > 0.95);
  for (const n of Object.keys(X.known)) assert(upto(n - 1).reduce((a, r) => a + X.count(r, n - r).least, 1n) <= BigInt(X.known[n]), n);
  const all = upto(10).reduce((a, r) => a + X.count(r, 11 - r).least, 1n);
  assert(all > 1773000000000000n && all < 1774274116992171n, String(all));
  const e = (r, s) => (s * r * (r + 1)) / 2 - r * r - s * s;
  eq([e(6, 4), e(5, 5), e(7, 3), e(20, 10)], [32, 25, 26, 1600]);
  for (let m = 1; m < 20; m++) eq(e(2 * m, m), 2 * m ** 3 - 4 * m ** 2);
  eq(String(2n ** 1599n).length, 482);
  for (let r = 2; r < 12; r++) for (let s = 1; s < (r * (r + 1)) / 2; s++) assert(2n * X.count(r, s).full >= X.count(r, s).all);
}
// sixteen, thirty, five eighths, three times
{
  const times = (A, B) => { const a = A.length, b = B.length; return Array.from({ length: a * b }, (_, x) => Array.from({ length: a * b }, (_, y) => A[x % a][y % a] + a * B[Math.floor(x / a)][Math.floor(y / a)])); };
  const Z = (n) => upto(n).map((_, x) => upto(n).map((_, y) => (x + y) % n)), Q = X.half(4, 3, 2);
  const A = times(Z(4), Z(4)), B = times(Z(2), Q);
  eq(X.profile(A), X.profile(B)), eq(X.profile(A), `1 ${"2 ".repeat(3)}${"4 ".repeat(12)}`.trim()), assert(X.commutes(A) && !X.commutes(B));
  for (const [m, n] of [[15, 4], [255, 8]]) eq(upto(m).filter((t) => (t * t) % m === 1).length, n);
  const seen = new Set();
  for (const t of upto(15)) if ((t * t) % 15 === 1) seen.add(X.profile(X.half(15, t, 0)));
  eq(seen.size, 4);
  for (const T of [Q, X.half(4, 3, 0)]) eq(T.reduce((n, row, x) => n + row.filter((z, y) => z === T[y][x]).length, 0) / 64, 5 / 8);
  const H = upto(27).map((_, a) => upto(27).map((_, b) => { const f = (x) => [x % 3, Math.floor(x / 3) % 3, Math.floor(x / 9)], [x, y, w] = f(a), [p, q, v] = f(b); return ((x + p) % 3) + 3 * ((y + q) % 3) + 9 * ((w + v + x * q) % 3); }));
  assert(X.isGroup(H) && !X.commutes(H)), eq(X.profile(H), `1${" 3".repeat(26)}`);
  // two clocks
  for (const p of upto(8)) for (const q of upto(8)) eq(X.orders(times(Z(p), Z(q))).includes(p * q), gcd(p, q) === 1);
}
