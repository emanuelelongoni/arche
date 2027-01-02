// By numbers: what the pieces and the text say.
import assert from "node:assert/strict";
import * as X from "./math.js";
const { range } = X, eq = assert.deepEqual, near = (a, b, e = 1e-9) => assert(Math.abs(a - b) < e, `${a} ${b}`);
const words = (n) => range(2 ** n).map((i) => (n ? i.toString(2).padStart(n, "0") : "").replaceAll("0", "H").replaceAll("1", "T"));

// ---- a single word ----
const times = (a, b) => { const c = Array(a.length + b.length - 1).fill(0); a.forEach((x, i) => b.forEach((y, j) => (c[i + j] += x * y))); return c; };
const series = (p, q, n) => { const a = []; for (let i = 0; i < n; i++) a.push((p[i] ?? 0) - q.slice(1).reduce((s, c, j) => s + (i > j ? c * a[i - j - 1] : 0), 0)); return a; };
for (const k of [1, 2, 3, 4, 5]) for (const w of words(k)) {
  const c = Array(k).fill(0);
  X.overlaps(w).forEach((l) => (c[k - l] = 1));
  const q = times(c, [1, -2]);
  q[k] = (q[k] ?? 0) + 1;
  const a = X.without(w, 14);
  eq(series(c, q, 15), a);
  eq(range(9).map((n) => words(n).filter((v) => !v.includes(w)).length), a.slice(0, 9));
  const long = X.without(w, 900);
  if (k < 4) near(long.reduce((s, v, n) => s + v / 2 ** n, 0), X.weight(w), 1e-6);
}
eq([X.weight("HT"), X.weight("HH"), X.weight("HHH")], [4, 6, 14]);
eq([X.without("HT", 10)[10], X.without("HH", 10)[10], X.without("HH", 3)[3]], [11, 144, 5]);
eq(X.without("HHT", 30), X.without("HTT", 30));
for (const k of [1, 2, 3, 4]) for (const v of words(k)) for (const w of words(k)) assert.equal(X.without(v, 12).join() === X.without(w, 12).join(), X.overlaps(v).join() === X.overlaps(w).join());

// ---- two words ----
/** The chance that a comes before b, by going on with all positions. */
const first = (a, b) => { let now = new Map([["", 1]]), p = 0; for (let n = 0; n < 1500; n++) { const on = new Map(); for (const [s, v] of now) for (const l of "HT") { const t = (s + l).slice(-a.length); if (t === a) p += v / 2; else if (t !== b) on.set(t, (on.get(t) ?? 0) + v / 2); } now = on; } return p; };
for (const a of words(3)) for (const b of words(3)) if (a !== b) { const [p, q] = X.odds(a, b); assert(p > 0 && q > 0); near(first(a, b), p / (p + q), 1e-9); }
for (const a of words(3)) { const [p, q] = X.odds(a, X.answer(a)); assert(X.answer(a) !== a && q >= 2 * p); }
eq([["HHT", "HTT"], ["HTT", "TTH"], ["TTH", "THH"], ["THH", "HHT"]].map(([a, b]) => X.odds(a, b)).map(([p, q]) => p / q), [2, 3, 2, 3]);
eq([...X.odds("THTH", "HTHH"), X.weight("THTH"), X.weight("HTHH")], [18, 10, 20, 18]);

// ---- dominoes ----
const piles = (places, n) => { let all = new Map([["", []]]); for (let i = 0; i < n; i++) all = new Map([...all.values()].flatMap((P) => range(places).map((p) => { const Q = X.fall(P, p); return [X.look(Q), Q]; }))); return [...all.values()]; };
for (const [places, q] of [[3, [1, -3, 1]], [4, [1, -4, 3]]]) for (const n of range(7)) {
  const P = piles(places, n);
  assert.equal(P.length, X.quotient(q, 8)[n]);
  assert.equal(P.reduce((s, p) => s + X.orders(p), 0), places ** n);
  if (places === 4) assert.equal(P.length, (3 ** (n + 1) - 1) / 2);
}
eq(X.quotient([1, -3, 1], 5), [1, 3, 8, 21, 55]);

// ---- up and down ----
const perms = (n) => (n ? perms(n - 1).flatMap((p) => range(n).map((i) => [...p.slice(0, i), n, ...p.slice(i)])) : [[]]);
const turns = (p, up) => p.every((v, i) => !i || v > p[i - 1] === ((i % 2 === 1) === up)), T = X.triangle(14), z = T.map((r) => r.at(-1));
eq(z.slice(0, 8), [1, 1, 1, 2, 5, 16, 61, 272]);
for (const n of range(8)) assert.equal(perms(n).filter((p) => turns(p, true)).length, z[n]);
for (const n of [1, 2, 3, 4, 5, 6]) eq(range(n + 1).map((k) => perms(n + 1).filter((p) => p[0] === k + 1 && turns(p, false)).length), T[n]);
eq([z[10], z[11]], [50521, 353792]);
near((22 * z[10]) / z[11], 3.14157, 5e-6);
const fact = (n) => range(n).reduce((a, i) => a * (i + 1), 1);
near(z.reduce((s, v, n) => s + (v * 0.3 ** n) / fact(n), 0), Math.tan(0.15 + Math.PI / 4), 1e-8);
near(1 / Math.cos(0.3) + Math.tan(0.3), Math.tan(0.15 + Math.PI / 4));
const r = X.races(13);
eq(r.slice(0, 10), [1, 1, 3, 13, 75, 541, 4683, 47293, 545835, 7087261]);
for (let n = 1; n < 13; n++) assert.equal(Math.round(X.growing.races[2](n)), r[n]);
near(X.growing.races[2](3), 12.996, 5e-4);
for (const [, a, f] of Object.values(X.growing)) near(a[12] / f(12), 1, 1e-4);

// ---- odd or even ----
const odd = Object.fromEntries(Object.entries(X.parity).map(([k, [, f]]) => [k, f(512)]));
odd.brackets.forEach((v, n) => assert.equal(v, +Number.isInteger(Math.log2(n + 1))));
odd.fibonacci.forEach((v, n) => assert.equal(v, +(n % 3 < 2)));
let C = [1n], F = [1n], p = [1n, ...Array(511).fill(0n)], row = [1n], pas = [];
for (let n = 1n; n < 20n; n++) C.push((C.at(-1) * (4n * n - 2n)) / (n + 1n));
eq(C.map((v) => Number(v % 2n)), odd.brackets.slice(0, 20));
assert(C[15] === 9694845n && C[7] === 429n);
for (let m = 1; m < 512; m++) for (let n = m; n < 512; n++) p[n] += p[n - m];
eq(p.map((v) => Number(v % 2n)), odd.sums);
while (pas.length < 512) pas.push(...row), (row = range(row.length + 1).map((i) => (row[i - 1] ?? 0n) + (row[i] ?? 0n)));
eq(pas.slice(0, 512).map((v) => Number(v % 2n)), odd.choose);
{ const e = range(20).flatMap((k) => [(k * (3 * k - 1)) / 2, (k * (3 * k + 1)) / 2]), s = new Set(e); for (let n = 1; n < 512; n++) assert.equal([...s].filter((m) => m <= n).reduce((a, m) => a ^ odd.sums[n - m], 0), 0); }

// ---- how many terms ----
eq(X.guesses.tails[1].slice(0, 7), [1, 2, 4, 8, 16, 31, 61]);
eq(X.guesses.disc[1].slice(0, 7), [1, 2, 4, 8, 16, 31, 57]);
for (const key of ["tails", "disc"]) { const a = X.guesses[key][1]; for (let m = 10; m < 15; m++) { const g = X.shortest(a.slice(0, m)); assert.equal(g.r, 5); eq(X.next(a.slice(0, m), g), [BigInt(a[m]), 1n]); } }
for (const [, a] of Object.values(X.guesses)) for (let m = 2; m < 15; m++) { const { r: L, c } = X.shortest(a.slice(0, m)); for (let n = L; n < m; n++) near(c.reduce((s, [x, y], i) => s + (Number(x) / Number(y)) * a[n - 1 - i], 0) / a[n], 1, 1e-6); }

// ---- the problems ----
eq(X.overlaps("ABRACADABRA"), [1, 4, 11]);
{ const y = (26 ** 11 + 26 ** 4 + 26) / 10 / 3.156e7; assert(y > 1e7 && y < 1.3e7); }
const B = [1n]; for (let n = 1; n < 122; n++) { const sq = range(n).map((i) => range(i + 1).reduce((s, j) => s + B[j] * B[i - j], 0n)); B.push(range(n).reduce((s, i) => s + sq[i] * B[n - 1 - i], 0n)); }
eq(B.slice(0, 6).map(Number), [1, 1, 3, 12, 55, 273]);
B.forEach((v, n) => { const j = Math.round(Math.log(2 * n + 1) / Math.log(3)); assert.equal(Number(v % 3n), +(3 ** j === 2 * n + 1)); });
{ const f = [1n], a = [1n]; for (let n = 1n; n < 60n; n++) f.push(f.at(-1) * n); for (let n = 1; n < 60; n++) a.push(range(n).reduce((s, k) => s + (f[n] / f[k] / f[n - k]) * a[k], 0n)); for (let n = 1; n < 56; n++) assert.equal(a[n] % 10n, a[n + 4] % 10n); eq(a.slice(1, 5).map((v) => Number(v % 10n)), [1, 3, 3, 5]); }
{ // the chances in a hundred tosses, and the growth
  const g = (w) => { const a = X.without(w, 100); return [a[100] / a[99], a[100] / 2 ** 100]; };
  const [a, b, c] = ["HHT", "HTH", "HHH"].map(g);
  near(a[0], (1 + Math.sqrt(5)) / 2, 1e-6); near(b[0], 1.755, 5e-4); near(c[0], 1.839, 5e-4); near(1 / b[0], 0.5698, 5e-5); near(1 / c[0], 0.5437, 5e-5);
  assert(c[1] > 2.5e-4 && c[1] < 3.5e-4 && a[1] > 1e-9 && a[1] < 1.3e-9);
}
for (let m = 0, at = 0; at + m < 512; at += ++m) assert.equal(odd.choose.slice(at, at + m + 1).reduce((s, v) => s + v, 0), 2 ** m.toString(2).replaceAll("0", "").length);
assert.equal(piles(3, 3).filter((P) => new Set(P.map(([p]) => p)).size === 3).length, 4);
for (const n of [1, 2, 3]) { // two numbers over the border
  const all = perms(2 * n).flatMap((p) => range(n + 1).map((j) => [p, 2 * (n - j)])).filter(([p, b]) => turns(p.slice(0, b), true) && p.slice(b).every((v, i, q) => !i || v > q[i - 1]));
  const move = ([p, b]) => [p, b === 0 || (b < 2 * n && p[b - 1] > p[b]) ? b + 2 : b - 2], keys = new Set(all.map(String));
  for (const a of all) { const b = move(a); assert(keys.has(String(b))); eq(move(b), a); }
  assert.equal(range(n + 1).reduce((s, j) => s + (-1) ** j * (fact(2 * n) / fact(2 * j) / fact(2 * n - 2 * j)) * z[2 * n - 2 * j], 0), 0);
}
{ // a folded strip: the last folding puts new creases between the old ones, and the first one divides the strip in two halves
  let bend = [], old = [];
  for (let k = 0; k < 9; k++) {
    bend = range(2 * bend.length + 1).map((i) => (i % 2 ? bend[(i - 1) / 2] : i % 4 ? 0 : 1));
    old = old.concat([1], old.map((v) => 1 - v).reverse());
  }
  eq(bend, old);
  const d = [0].concat(old).slice(0, 400), e = d.map((v, n) => (v + (n % 2 ? 0 : d[n / 2])) % 2);
  d.forEach((v, n) => {
    if (n) assert.equal(v, n.toString(2).replace(/10*$/, "").endsWith("1") ? 0 : 1);
    assert.equal((e[n] + (n >= 4 ? e[n - 4] : 0)) % 2, n === 1 ? 1 : 0);
  });
}
console.log("series-memory: all right");
