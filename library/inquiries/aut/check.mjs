// By numbers: what the pieces and the text say.
import assert from "node:assert/strict";
import * as X from "./math.js";
let seed = 11;
const rnd = () => (seed = (seed * 48271) % 2147483647) / 2147483647;
const fact = (n) => (n < 2 ? 1 : n * fact(n - 1)), near = (a, b, e = 1e-9) => assert(Math.abs(a - b) < e, `${a} is not ${b}`);
const key = (l) => l.map((q) => [...q].sort((a, b) => a - b).join()).sort().join(";");
const subsets = (l, k) => (k === 0 ? [[]] : l.flatMap((x, i) => subsets(l.slice(i + 1), k - 1).map((r) => [x, ...r])));
const hangs = (n, l) => { const s = new Set([0]); for (let c = 0; c !== s.size;) { c = s.size; for (const [a, b] of l) if (s.has(a) || s.has(b)) s.add(a), s.add(b); } return s.size === n; };

// networks: all of them, their shapes and symmetries, and that the random ones are equally likely
const all5 = subsets(X.pairs(5), 4).filter((l) => hangs(5, l)), by = {};
for (const l of all5) (by[X.shapeOf5(l)] ??= []).push(X.symmetries(5, l));
assert.deepEqual([by.star.length, by.chain.length, by.fork.length], [5, 60, 60]);
assert(by.star.every((s) => s === 24) && by.chain.every((s) => s === 2) && by.fork.every((s) => s === 2));
for (const [k, { roads }] of Object.entries(X.shapes5)) { assert.equal(X.shapeOf5(roads), k); assert.equal(new Set(X.orders([0, 1, 2, 3, 4]).map((o) => X.named(roads, o))).size, by[k].length); }
{ const c = new Map(); for (let i = 0; i < 125000; i++) { const k = key(X.network(5, rnd)); c.set(k, (c.get(k) ?? 0) + 1); } assert.equal(c.size, 125); assert([...c.values()].every((v) => Math.abs(v - 1000) < 160)); }
{ const all = subsets(X.pairs(6), 5).filter((l) => hangs(6, l)); assert.equal(all.length, 1296); const c = {}; for (const l of all) { const s = X.symmetries(6, l); c[s] = (c[s] ?? 0) + 1; } assert.deepEqual(c, { 2: 1080, 6: 120, 8: 90, 120: 6 }); }
// growing networks
{ const c = {}; for (let a = 0; a < 2; a++) for (let b = 0; b < 3; b++) for (let d = 0; d < 4; d++) { const k = X.shapeOf5([[0, 1], [a, 2], [b, 3], [d, 4]]); c[k] = (c[k] ?? 0) + 1; } assert.deepEqual([c.star, c.chain, c.fork], [2, 8, 14]); }

// four points: eleven shapes
const all4 = Array.from({ length: 64 }, (_, m) => X.pairs(4).filter((_, i) => (m >> i) & 1)), sh = new Map();
for (const l of all4) sh.set(X.shapeOf4(l), X.symmetries(4, l));
assert.equal(sh.size, 11); assert.deepEqual([...sh.values()].sort((a, b) => a - b), [2, 2, 2, 4, 4, 6, 6, 8, 8, 24, 24]); near([...sh.values()].reduce((s, v) => s + 1 / v, 0), 8 / 3);
for (const l of all4) assert.equal(all4.filter((m) => X.shapeOf4(m) === X.shapeOf4(l)).length, 24 / sh.get(X.shapeOf4(l)));

// drawings: the example with six points, no example with two to five, the shares, and the bound for forty
assert.equal(X.symmetries(6, [[0, 1], [1, 2], [2, 3], [3, 4], [5, 1], [5, 2]]), 1);
for (const n of [2, 3, 4, 5]) for (let m = 0; m < 2 ** ((n * (n - 1)) / 2); m++) assert(X.symmetries(n, X.pairs(n).filter((_, i) => (m >> i) & 1)) > 1);
{ const q = 40 * 2 ** -9.5; assert(q < 0.056 && (q * q) / (1 - q) < 0.004); }
for (const n of [4, 5, 6]) for (const o of X.orders([...Array(n).keys()])) {
  const m = o.filter((v, i) => v !== i).length; if (!m) continue; const seen = new Set(); let c = 0;
  for (const q of X.pairs(n)) { let k = `${q}`; if (seen.has(k)) continue; c++; for (let r = q; !seen.has((k = `${[...r].sort((a, b) => a - b)}`)); r = r.map((v) => o[v])) seen.add(k); }
  assert(c - (n * (n - 1)) / 2 <= (-m * (n - 2)) / 4 + 1e-9);
  const moved = X.pairs(n).filter((q) => `${q.map((v) => o[v]).sort((a, b) => a - b)}` !== `${q}`).length;
  assert(2 * moved >= m * (n - 2));
}
// the number of shapes of drawings, by the renamings that keep them, with whole numbers of any size
const parts = (n, most = n) => (n === 0 ? [[]] : Array.from({ length: Math.min(n, most) }, (_, i) => i + 1).flatMap((a) => parts(n - a, a).map((r) => [a, ...r])));
const gcd = (a, b) => (b ? gcd(b, a % b) : a), F = (n) => (n < 2n ? 1n : n * F(n - 1n));
const shapes = (n) => { let s = 0n; for (const l of parts(n)) { let e = 0, z = 1n; l.forEach((a, i) => { e += a >> 1; for (let j = 0; j < i; j++) e += gcd(a, l[j]); z *= BigInt(a); }); for (const a of new Set(l)) z *= F(BigInt(l.filter((b) => b === a).length)); s += (F(BigInt(n)) / z) * 2n ** BigInt(e); } return s / F(BigInt(n)); };
assert.equal(shapes(4), 11n); assert.equal(shapes(10), 12005168n); assert.equal(Math.round(2 ** 45 / fact(10)), 9695870);
{ const r = Number(shapes(20)) / (2 ** 190 / fact(20)); assert(r > 1 && r < 1.001); console.log("  twenty points:", r.toFixed(6)); }
// painted corners of a square
{ const D = [0, 1, 2, 3].flatMap((k) => [(i) => (i + k) % 4, (i) => (k - i + 4) % 4]); let w = 0, f = 0; for (let m = 0; m < 16; m++) { const s = D.filter((g) => [0, 1, 2, 3].every((i) => ((m >> i) & 1) === ((m >> g(i)) & 1))).length; w += 1 / (8 / s) / s; f += s; } near(w, 2); assert.equal(f, 48); }

// tables
for (const [k, n] of [["clock", 12], ["rectangle", 4]]) { const t = X.orders([0, 1, 2, 3]).map((o) => X.tableOf(k, o).join()); assert.equal(new Set(t).size, n); assert(t.every((x) => t.filter((y) => y === x).length === 24 / n)); }
assert.equal([4, 8, 8, 24, 168].reduce((s, v) => s + fact(8) / v, 0), 22080);
// the symmetries of all commutative groups with 2^m or 3^m elements that are small enough, by trying the images of a basis
const aut = (mods) => { const E = X.elements(mods), n = E.length, ord = (x) => { let k = 1, y = x; while (y.some(Boolean)) (y = y.map((v, i) => (v + x[i]) % mods[i])), k++; return k; }; let c = 0;
  const go = (im) => { if (im.length === mods.length) { const s = new Set(E.map((e) => mods.map((m, j) => e.reduce((t, v, i) => t + v * im[i][j], 0) % m).join())); c += s.size === n; return; } for (const x of E) if (mods[im.length] % ord(x) === 0) go([...im, x]); }; go([]); return c; };
assert.deepEqual([[8], [4, 2], [2, 2, 2], [4], [2, 2], [9], [3, 3], [9, 3]].map(aut), [4, 8, 168, 2, 6, 6, 48, 108]);

// patterns
for (const [n, kinds] of [[2, ["2"]], [3, ["3"]], [4, ["4", "2×2"]], [5, ["5"]]]) {
  let total = 0; const seen = new Set();
  for (const k of kinds) { const m = X.papers[k], E = X.elements(m), P = E.flatMap((a) => E.map((b) => [a, b])).filter(([a, b]) => X.allUsed(m, a, b)), set = new Set(P.map(([a, b]) => X.pattern(m, a, b))); assert.equal(set.size, P.length / aut(m)); total += set.size; set.forEach((x) => seen.add(x)); }
  let sum = 0; for (let d = 1; d <= n; d++) if (n % d === 0) sum += d; assert.equal(total, sum); assert.equal(seen.size, sum);
}

// random rules
const share = (p, n, mods, r) => { let v = 1 / aut(mods); for (let i = 1; i <= n; i++) v *= 1 - p ** -i; for (let i = n - r + 1; i <= n; i++) v *= 1 - p ** -i; return v; };
near(share(2, 1, [4], 1), 1 / 8);
for (const [p, n] of [[2, 1], [2, 2], [2, 5], [3, 3]]) { const c = {}, T = 60000; for (let i = 0; i < T; i++) { const k = X.left(p, X.rules(p, n, rnd)).join(); c[k] = (c[k] ?? 0) + 1; } for (const e of [[], [1], [2], [1, 1]]) if (e.length <= n) near((c[e.join()] ?? 0) / T, share(p, n, e.length ? e.map((x) => p ** x) : [1], e.length), 0.009); }
const c = (p) => { let v = 1; for (let i = 1; i < 60; i++) v *= 1 - p ** -i; return v; };
near(c(2), 0.288788, 1e-6); near(c(3), 0.560126, 1e-6); near(1 / c(2), 3.46275, 1e-5); near(1 - c(3), 0.43987, 1e-5); near(1 / c(2) , 3.4627, 1e-4);

// the strange formula: m = 1, 2, 3 for p = 2, 3, and the triangles
for (const p of [2, 3]) for (const m of [1, 2, 3]) {
  if (p === 3 && m === 3) continue;
  const left = parts(m).reduce((s, l) => s + 1 / aut(l.map((e) => p ** e)), 0);
  let right = 0; const go = (k, least, w) => { if (!k) return void (right += w); for (let i = least; i < 60; i++) go(k - 1, i, w * p ** -i); }; go(m, 1, 1); near(left, right, 1e-9);
}
{ // subgroups of Z^3 with 4 classes, by triangles and by groups
  let t = 0; for (let e = 0; e <= 2; e++) for (let f = 0; e + f <= 2; f++) t += 2 ** (2 * e + f);
  const gen = (m) => { const E = X.elements(m); let k = 0; for (const a of E) for (const b of E) for (const d of E) { const s = new Set(); for (let i = 0; i < 4; i++) for (let j = 0; j < 4; j++) for (let l = 0; l < 4; l++) s.add(m.map((q, u) => (i * a[u] + j * b[u] + l * d[u]) % q).join()); k += s.size === 4; } return k; };
  assert.equal(t, gen([4]) / 2 + gen([2, 2]) / 6);
}
// the scales
for (const [p, e, v] of [[2, [3], 4], [2, [2, 1], 8], [2, [1, 1, 1], 168], [3, [2], 6], [3, [1, 1], 48], [2, [], 1], [3, [2, 1], 108], [3, [2, 2, 2, 1, 1], 5639552984452608]]) assert.equal(X.symmetriesOf(p, e), v);
assert.deepEqual([X.madeOf(0, 3), X.madeOf(0, 0), X.network(1)], [[[]], [], []]);
for (const p of [2, 3]) for (const m of [1, 2, 3]) near(X.partitions(m).reduce((s, e) => s + 1 / X.symmetriesOf(p, e), 0), X.madeOf(m, 400).reduce((s, e) => s + p ** -e.reduce((a, b) => a + b, 0), 0), 1e-4);
// the ten shapes on the scales weigh 61/24, and the bound for the infinite product
assert.equal(new Set(X.ten.map(X.shapeOf4)).size, 10); near(X.ten.reduce((s, l) => s + 1 / X.symmetries(4, l), 0), 61 / 24); assert(!X.ten.some((l) => X.shapeOf4(l) === X.shapeOf4([[0, 1], [2, 3]])));
for (const p of [2, 3, 5, 7]) assert(c(p) > (1 - 1 / p) * (1 - 1 / (p * (p - 1))) && (1 - 1 / p) * (1 - 1 / (p * (p - 1))) >= 1 / 4);
// two rules, all tables modulo 2 and modulo 4
{ const T = {}; for (let i = 0; i < 256; i++) { const [a, b, d, e] = [i & 3, (i >> 2) & 3, (i >> 4) & 3, (i >> 6) & 3]; if ((a * e - b * d) % 2) T.none = (T.none ?? 0) + 1; else if ([a, b, d, e].every((v) => v % 2 === 0)) T.even = (T.even ?? 0) + 1; } near(T.none / 256, 3 / 8); near(share(2, 2, [1], 0), 3 / 8); near(share(2, 2, [2], 1), 9 / 32); near(share(2, 2, [2, 2], 2), 3 / 128); }
assert.deepEqual(X.left(2, [[3, 7], [6, 2]]), [2]);
// the law at once
assert.equal(fact(11) / (24 * 24 * 2), 34650); assert.equal(fact(8) / (16 * 24), 105);
{ // the eight symmetries of the motions of a square
  const mul = ([i, a], [j, b]) => [(i + (a ? 4 - j : j)) % 4, a ^ b], E = [0, 1, 2, 3].flatMap((i) => [[i, 0], [i, 1]]), pow = (x, k) => (k ? mul(pow(x, k - 1), x) : [0, 0]); let k = 0;
  for (const r of E) for (const m of E) { const f = ([i, a]) => mul(pow(r, i), a ? m : [0, 0]); k += new Set(E.map((x) => f(x).join())).size === 8 && E.every((x) => E.every((y) => f(mul(x, y)).join() === mul(f(x), f(y)).join())); } assert.equal(k, 8); }
// the problems
assert.equal(1 + 20 + 15 + 180, 216); assert.equal(2280 / 120, 19); assert.equal(2280 / 3600, 19 / 30);
{ const P = []; for (let m = 8; m < 16; m++) if ([0, 1].every((x) => ((m >> 3) * x + ((m >> 2) & 1) * x + ((m >> 1) & 1) * x + (m & 1)) % 2)) P.push(m); assert.deepEqual(P, [11, 13]); }
console.log("aut: all numbers agree");
