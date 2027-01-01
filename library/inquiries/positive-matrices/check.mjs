// By numbers: what the pieces and the text say.
import assert from "node:assert/strict";
import * as X from "./math.js";
const near = (a, b, e = 1e-6) => assert(Math.abs(a - b) <= e * (1 + Math.abs(b)), `${a} is not ${b}`);
const L = Math.log2, PHI = X.PHI;
const all = (n, k = 2) => Array.from({ length: k ** n }, (_, x) => x.toString(k).padStart(n, "0"));
/** The zero of a function that falls. */
const root = (f, a, b) => { for (let i = 0; i < 200; i++) { const m = (a + b) / 2; f(m) > 0 ? (a = m) : (b = m); } return a; };
const bricks = (l) => root((x) => l.reduce((s, k) => s + x ** -k, 0) - 1, 1 + 1e-9, 9);
const run = (a, b) => Array.from({ length: b - a + 1 }, (_, i) => a + i);

// Rows without neighbouring ones, and their twins.
for (let n = 1; n < 13; n++) {
  const a = all(n).filter((w) => !w.includes("11")).length;
  assert.equal(a, X.fib(n)); assert.equal(X.count(X.RULES.apart, n), n < 3 ? 2 ** n : a);
  if (n > 1) assert.equal(all(n).filter((w) => !/000|111/.test(w)).length, 2 * X.fib(n - 1));
}
assert.equal(X.fib(20), 17711); assert(2 ** 14 < 17711); near(2 ** 20 / 17711, 60, 0.03); near(2 ** 30 / X.fib(30), 500, 0.03);
near(L(PHI), 0.694, 1e-3);

// All 256 rules by blocks of three: the growth against the count, and the crossroads.
for (let m = 0; m < 256; m++) {
  const off = X.BLOCKS.filter((b) => (m >> b) & 1), l = X.growth(off), n = 240, a = X.count(off, n);
  if (m % 7 === 0) assert.equal(X.count(off, 9), all(9).filter((w) => !off.some((b) => w.includes(X.name(b)))).length);
  if (!l) assert.equal(a, 0); else { assert(a >= l ** n * (1 - 1e-9)); assert(L(a) - n * L(l) < 4 * L(n)); }
}
near(X.growth(X.RULES.apart), PHI); for (let n = 1; n < 30; n++) near(X.fib(n), (PHI ** (n + 2) - (-1 / PHI) ** (n + 2)) / Math.sqrt(5), 1e-9); assert.equal(X.count([2, 4, 5, 6], 9), 10); near(X.growth([2, 4, 5, 6]), 1);
near(X.growth([0]), 1.8393, 1e-4); near(X.growth([1]), PHI); near(X.growth([2]), 1.7549, 1e-4); near(X.growth([5]), X.growth([2]));
near(X.growth([0]), bricks([1, 2, 3])); { const l = X.growth([2]); near(1 / (l - 1) / (l * (l - 1)), 1); }

// The telegraph and the disc.
near(L(bricks([2, 4, 5, 7, 8, 10])), 0.539, 1e-3);
near(bricks(run(3, 11)), 1.456, 1e-3); near(L(bricks(run(3, 11))), 0.542, 1e-3); near(8 / 17, 0.471, 1e-3); near(8 / 17 / 0.5418, 7 / 8, 0.01);
for (const [k, a] of [[1, 3], [2, 13], [3, 55], [4, 233], [5, 987], [6, 4181]]) { assert.equal(X.fib(3 * k - 1), a); assert.equal(a > 4 ** k, k === 6); }
// The machine: all rows of ten bits, no neighbouring ones, read back, and one scratch spoils at most two neighbouring pairs.
for (const w of all(10)) {
  const bits = [...w].map(Number), z = X.encode(bits);
  assert(!z.join("").includes("11")); assert.deepEqual(X.decode(z), bits);
  z.forEach((_, i) => { const y = [...z]; y[i] ^= 1; const bad = X.decode(y).flatMap((b, j) => (b === bits[j] ? [] : [j >> 1])); assert(bad.every((p) => p === Math.floor(i / 3) || p === Math.floor(i / 3) - 1)); });
}

// The coin.
near(X.surprise(0.5), 2 / 3); near(X.surprise(1 / PHI ** 2), L(PHI)); near(1 / PHI ** 2, 0.382, 1e-3);
for (let p = 0; p <= 1; p += 0.01) assert(X.surprise(p) <= L(PHI));
{ const r = X.coinRow(0.5, 200000); near(r.reduce((s, x) => s + x, 0) / r.length, 1 / 3, 0.01); }

// From both ends.
{
  const o = X.ones(X.RULES.apart, 20);
  near(o[19], 6765 / 17711); near(o[9], (55 * 89) / 17711); near(o[9], 0.276, 1e-3); near(o[9], 1 / (1 + PHI ** 2), 1e-4);
  for (const off of Object.values(X.RULES)) assert(X.ones(off, 20).every((p) => p >= 0 && p <= 1));
  for (const off of Object.values(X.RULES)) { const w = all(9).filter((s) => !off.some((b) => s.includes(X.name(b)))); X.ones(off, 9).forEach((p, i) => near(p, w.filter((s) => s[i] === "1").length / w.length)); }
}
// The law for tables with weights, against writers by chance.
{
  const r = X.dice(77);
  for (let q = 0; q < 200; q++) {
    const n = 3, M = Array.from({ length: n }, (_, i) => Array.from({ length: n }, (_, j) => (r() < 0.3 && j !== (i + 1) % n ? 0 : 2 * r() + 0.01)));
    let v = [1, 1, 1], l = 1; for (let k = 0; k < 4000; k++) { const w = M.map((m, i) => v[i] + m.reduce((s, x, j) => s + x * v[j], 0)); l = Math.max(...w); v = w.map((x) => x / l); } l -= 1;
    const best = M.map((m, i) => m.map((x, j) => (x * v[j]) / (l * v[i]))), any = M.map((m) => { const w = m.map((x) => (x ? r() : 0)), s = w.reduce((a, b) => a + b); return w.map((x) => x / s); });
    const worth = (Q) => { let s = [1, 0, 0]; for (let k = 0; k < 4000; k++) s = s.map((x, j) => (x + s.reduce((a, y, i) => a + y * Q[i][j], 0)) / 2); return s.reduce((a, x, i) => a + x * Q[i].reduce((b, y, j) => (y ? b + y * L(M[i][j] / y) : b), 0), 0); };
    near(worth(best), L(l), 1e-6); assert(worth(any) <= L(l) + 1e-9);
  }
}
// Prices.
near(X.rho(0), PHI); near(X.rho(1), 2); near(X.priced(1).pairs, 0.25);
{
  const t = root((t) => 0.1 - X.priced(t).pairs, 0.01, 1), b = L(X.rho(t)) - 0.1 * L(t);
  near(t, 0.475, 1e-3); near(2 ** b, 1.908, 1e-3); near(b, 0.932, 1e-3); near(X.priced(t).surprise, b);
  near(t, 0.474861740644, 1e-9); for (let u = 0; u < 4; u += 0.01) { const r = X.rho(u); assert(X.priced(u + 0.01).pairs > X.priced(u).pairs); near(X.priced(u).pairs, ((u / r) * (r - 1) ** 2) / (1 + (r - 1) ** 2)); }
  for (const u of [0.1, 0.3, 0.6, 1]) assert(X.rho(u) * u ** -0.1 >= 2 ** b);
  for (const u of [0.2, 1, 3]) { const h = 1e-6; near((u * (X.rho(u + h) - X.rho(u - h))) / (2 * h) / X.rho(u), X.priced(u).pairs, 1e-5); near(X.priced(u).surprise + X.priced(u).pairs * L(u), L(X.rho(u))); }
  const z = X.pricedRow(t, 300000); near(z.filter((s, i) => s && z[i + 1]).length / z.length, 0.1, 0.01);
}

// Rows with at most a tenth of pairs: no list of blocks describes them.
assert.equal(all(10).filter((w) => [...w].filter((s, i) => s === "1" && w[i + 1] === "1").length <= 1).length, 379);
// Places and arrows by blocks: as many rows of n signs as walks with n - k arrows, also with three signs.
for (const [k, off] of [[1, ["2"]], [1, []], [2, ["00", "121"]], [3, ["11", "2"]], [2, ["012", "1"]]]) {
  const ok = (w) => !off.some((b) => w.includes(b)), v = all(k, 3).filter(ok), e = all(k + 1, 3).filter(ok);
  let w = v.map(() => 1);
  for (let n = k; n < 9; n++) { assert.equal(w.reduce((a, b) => a + b, 0), all(n, 3).filter(ok).length); w = v.map((p) => e.reduce((a, x) => a + (x.startsWith(p) ? w[v.indexOf(x.slice(1))] : 0), 0)); }
}
// Without 00 the rule of the last problem falls to the golden ratio.
{ const a = (n) => all(n, 3).filter((s) => !/2[01]|00/.test(s)).length; near(a(11) / a(10), PHI, 0.01); }

// Brackets.
for (let n = 1; n < 8; n++) { const a = all(n, 4).filter((w) => X.fits([...w].map((c) => "()[]"[c]))).length; assert(a >= 3 ** n && a <= (n + 1) * 3 ** n); }
for (let s = 1; s < 30; s++) for (const m of [false, true]) { const w = X.brackets(200, s, m); assert(X.fits(w)); }
{ const f = (m) => X.brackets(60000, 5, m).filter((c) => "([".includes(c)).length / 60000; near(f(false), 2 / 3, 0.01); near(f(true), 1 / 3, 0.01); }
{ // one stream of dice for many texts: the first decision is fair, and the mirror turns back
  const r = X.dice(20270101), N = 30000, c = { "(": 0, "[": 0, ")": 0, "]": 0 };
  for (let k = 0; k < N; k++) { const w = X.brackets(72, r); c[w[0]]++; if (k < 50) { assert(X.fits(X.mirrored(w))); assert.deepEqual(X.mirrored(X.mirrored(w)), w); } }
  near(c["("] / N, 1 / 3, 0.01); near(c["["] / N, 1 / 3, 0.01); near(c[")"] / N, 1 / 6, 0.01);
}
assert(X.fits([...")]("]) && X.fits([..."([])"]) && !X.fits([..."(]"]) && !X.fits([..."([)]"]) && !X.fits([..."([]]"]));

// Sheets.
{
  const K = 1.5030480824753;
  for (let k = 1; k < 6; k++) { const [a, b] = X.between(k), [d, u] = X.millionths(k).map(Number); assert(a < K && K < b); assert(d === Math.floor(a * 1e6) && u === Math.ceil(b * 1e6) && d < u); }
  assert.equal(X.fib(12), 377); near(X.strip(12) ** (1 / 12), 1.512, 1e-3); assert(X.strip(12) ** (1 / 12) <= 1.512);
  const [a, b] = X.millionths(3); assert(a >= 1503040n && b <= 1503520n); near(L(K), 0.588, 1e-3);
  near(X.strip(2) , 1 + Math.SQRT2);
  // The widths 15 and 16: a positive column v of whole numbers encloses the growth between the least and the greatest (Tv)_i / v_i.
  const ends = (m, ring) => {
    const s = Array.from({ length: 2 ** m }, (_, x) => x).filter((x) => !(x & (x >> 1)) && !(ring && x & 1 && x >> (m - 1))), next = s.map((x) => s.flatMap((y, j) => (x & y ? [] : [j])));
    let v = s.map(() => 1);
    for (let q = 0; q < 120; q++) { const w = next.map((l, i) => l.reduce((a, j) => a + v[j], v[i])), r = Math.max(...w); v = w.map((x) => x / r); }
    const z = v.map((x) => BigInt(Math.round(x * 1e14))), w = next.map((l) => l.reduce((a, j) => a + z[j], 0n));
    assert(z.every((x) => x > 0n));
    let lo = 0, hi = 0;
    w.forEach((x, i) => { if (x * z[lo] < w[lo] * z[i]) lo = i; if (x * z[hi] > w[hi] * z[i]) hi = i; });
    return [[w[lo], z[lo]], [w[hi], z[hi]]];
  };
  const M = 10n ** 6n, [[p, q]] = ends(16), [, [r, t]] = ends(15), [, [x, y]] = ends(16, true);
  assert(p * t * M > 1503048n * q * r); assert(x * M ** 16n < 1503049n ** 16n * y);
}
// The problems.
for (let n = 1; n < 9; n++) { const w = all(n, 3); assert.equal(w.filter((s) => !/2[01]/.test(s)).length, 2 ** (n + 1) - 1); assert.equal(w.filter((s) => !/2[01]|22/.test(s)).length, 2 ** n + 2 ** (n - 1)); }
near(L(1 + Math.SQRT2), 1.272, 1e-3); near(bricks([1, 2]), PHI);

// Every sentence of the pieces is made of numbers.
const said = [X.sayRow([0, 1, 0], false), X.sayRow([1], true), ...[0, 6, 12].flatMap((k) => [X.sayCoin(k / 12), X.sayPrice(k / 3)]), X.sayMiddle([1], 20, 5), X.saySheet(3), X.sayRule([]), X.sayRule([2, 4, 5, 6]), X.sayRule(X.BLOCKS), X.sayBrackets(X.brackets(72, 7, true), true)];
said.forEach((s) => assert(!/NaN|undefined|Infinity/.test(s), s));
