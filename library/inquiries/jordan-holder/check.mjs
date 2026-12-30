// By numbers: what the pieces and the text say.
import assert from "node:assert/strict";
import * as X from "./math.js";
let seed = 7;
const rnd = (n) => (seed = (seed * 48271) % 2147483647) % n;

// the heap: every rule T(a+b) - T(a) - T(b) gives one result, and a + b does not
const results = (n, f, memo = new Map()) => {
  if (n === 1) return new Set([0]);
  if (!memo.has(n)) memo.set(n, new Set(Array.from({ length: n - 1 }, (_, i) => i + 1).flatMap((a) => [...results(a, f, memo)].flatMap((x) => [...results(n - a, f, memo)].map((y) => x + y + f(a, n - a))))));
  return memo.get(n);
};
assert.deepEqual([...results(10, (a, b) => a * b)], [45]);
assert.deepEqual([...results(4, (a, b) => a + b)].sort(), [8, 9]);
for (let n = 1; n < 12; n++) assert.deepEqual([...results(n, (a, b) => (a * b * (a + b - 2)) / 2)], [(n * (n - 1) * (n - 2)) / 6 + 0]);
assert.deepEqual(X.split([4, 3], 1, 2), [4, 2, 1]);

// the signs
assert(X.isAssociative("sum") && X.isAssociative("large") && !X.isAssociative("beats"));
const row = [2, 2, 0, 1, 0, 0];
assert.equal(X.ends(row, "sum").size, 1); assert.equal(X.ends(row, "large").size, 1); assert(X.ends(row, "beats").size > 1);
console.log("  last signs with the third table:", [...X.ends(row, "beats")].join(" "));

// sand: random plays of the same heap
for (const heap of X.heapsOfSand) {
  const seen = new Set();
  for (let t = 0; t < 200; t++) {
    let s = [...heap], count = s.map(() => 0);
    for (let h; (h = X.tooHigh(s)).length;) { const i = h[rnd(h.length)]; s = X.fall(s, 4, i); count[i]++; assert(s.every((v) => v >= 0)); }
    seen.add(`${s}|${count}`);
  }
  assert.equal(seen.size, 1);
  console.log("  falls:", [...seen][0].split("|")[1].split(",").reduce((a, b) => a + +b, 0));
}
// three people
const give = (s, i) => s.map((v, j) => (i === j ? v - 2 : v + 1));
assert.deepEqual(give([3, 0, 0], 0), [1, 1, 1]); assert.deepEqual([0, 1, 2].reduce((s, i) => give(s, i), [2, 1, 0]), [2, 1, 0]);

// the hexagon: groups, normal in the one above, nothing between, and all steps are there
const mul = ([k, s], [l, t]) => [(k + (s ? 6 - l : l)) % 6, s ^ t], inv = ([k, s]) => (s ? [k, s] : [(6 - k) % 6, 0]), key = (g) => g.join();
const set = (g) => new Set(X.groups[g].has.map(key));
for (const [name, g] of Object.entries(X.groups)) { const S = set(name); assert.equal(S.size, g.size); for (const a of g.has) for (const b of g.has) assert(S.has(key(mul(a, b)))); }
const closure = (gens) => { let S = new Map([["0,0", [0, 0]], ...gens.map((g) => [key(g), g])]); for (let n = 0; n !== S.size;) { n = S.size; for (const a of [...S.values()]) for (const b of [...S.values()]) S.set(key(mul(a, b)), mul(a, b)); } return [...S.values()]; };
const subs = new Map(); for (const a of X.groups.all.has) for (const b of X.groups.all.has) { const H = closure([a, b]); subs.set(H.map(key).sort().join(";"), H); }
const normalIn = (G) => [...subs.values()].filter((H) => H.length < G.length && H.every((h) => G.some((g) => key(g) === key(h)) && G.every((g) => H.some((x) => key(x) === key(mul(mul(g, h), inv(g)))))));
for (const [name, g] of Object.entries(X.groups)) {
  const N = normalIn(g.has), max = N.filter((H) => !N.some((K) => K.length > H.length && H.every((h) => K.some((k) => key(k) === key(h)))));
  assert.deepEqual(max.map((H) => H.map(key).sort().join(";")).sort(), X.next(name).map((n) => X.groups[n].has.map(key).sort().join(";")).sort(), name);
}
assert.equal(X.waysDown().length, 4); for (const w of X.waysDown()) assert.deepEqual(X.piecesOf(w).sort(), [2, 2, 3]);

for (const H of X.waysDown()) for (const K of X.waysDown()) {
  const q = X.refine(H, K), a = X.piecesOf(H), b = X.piecesOf(K), prod = (l) => l.reduce((x, y) => x * y, 1);
  a.forEach((v, i) => { assert.equal(prod(q[i]), v); assert.equal(q[i].filter((x) => x > 1).length, 1); }); b.forEach((v, j) => assert.equal(prod(q.map((r) => r[j])), v));
}
{ const three = X.waysDown().filter((w) => w[2] === "thirds"); assert.equal(three.length, 3); for (const H of three) for (const K of three) assert.deepEqual(X.refine(H, K), H === K ? [[2, 1, 1], [1, 2, 1], [1, 1, 3]] : [[1, 2, 1], [2, 1, 1], [1, 1, 3]]); }
// two first steps from the whole and the meeting: what the text says of the hexagon
assert.deepEqual(X.next("turns").filter((g) => X.next("one").includes(g)), ["thirds"]);
// the mirrors of the second triangle group go through midpoints of sides, those of the first through corners
const corner = ([k, s], v) => (((s ? k - v : k + v) % 6) + 6) % 6;
const fixes = (g) => [0, 1, 2, 3, 4, 5].filter((v) => corner(g, v) === v).length;
assert(X.groups.one.has.filter(([, s]) => s).every((g) => fixes(g) === 2)); assert(X.groups.two.has.filter(([, s]) => s).every((g) => fixes(g) === 0));

// cards: all plays of all orders of five cards have as many moves as wrong pairs, and 3 2 1 meets after two more moves each
const wrongPairs = (r) => r.flatMap((x, i) => r.slice(i + 1).filter((y) => y < x)).length;
const swaps = (r) => r.slice(1).flatMap((y, i) => (y < r[i] ? [[...r.slice(0, i), y, r[i], ...r.slice(i + 2)]] : []));
const perms = (l) => (l.length ? l.flatMap((x, i) => perms([...l.slice(0, i), ...l.slice(i + 1)]).map((p) => [x, ...p])) : [[]]);
for (const r of perms([1, 2, 3, 4, 5])) for (const t of swaps(r)) assert.equal(wrongPairs(t), wrongPairs(r) - 1);
{ const [a, b] = swaps([3, 2, 1]); const [a1] = swaps(a), [b1] = swaps(b); assert.notDeepEqual(a1, b1); assert.deepEqual(swaps(a1), swaps(b1)); assert.equal(swaps(a).length + swaps(b).length, 2); }
// 100! has 158 digits, and the pieces of a clock with 60 hours are 2, 2, 3, 5
{ let f = 1n; for (let k = 2n; k <= 100n; k++) f *= k; assert.equal(`${f}`.length, 158); }

// tables for two
const gcd = (a, b) => (b ? gcd(b, a % b) : a);
for (let a = 1; a < 40; a++) for (let b = 1; b < 40; b++) for (let c = 1; c < 40; c++) if ((a * b) % c === 0) { const d = (a * b) / c, x = gcd(a, c), y = a / x, z = c / x, w = b / z; assert(Number.isInteger(w) && y * w === d); }
const solve = (p) => X.choices(p, 0).flatMap((x) => X.choices(p, 0).flatMap((y) => X.choices(p, 1).flatMap((z) => X.choices(p, 1).filter((w) => X.fits(p, [x, y, z, w]).every(Boolean)).map((w) => [x, y, z, w]))));
assert.deepEqual(X.puzzles.map((p) => solve(p).length > 0), [true, true, false]); console.log("  tables:", X.puzzles.map((p) => solve(p).map((s) => s.join(" ")).join(" / ") || "none").join("; "));

// the carry
const c = (a, b) => (a + b > 9 ? 1 : 0);
for (let a = 0; a < 10; a++) for (let b = 0; b < 10; b++) for (let d = 0; d < 10; d++) { const l = c(a, b) + c((a + b) % 10, d); assert.equal(l, c(b, d) + c(a, (b + d) % 10)); assert.equal(l, Math.floor((a + b + d) / 10)); }

// one forgotten carry
{ const k = (a, b) => (a === 5 && b === 5 ? 0 : c(a, b)); assert.notEqual((k(5, 5) + k(0, 1)) % 10, (k(5, 1) + k(5, 6)) % 10); }
// every table that fits gives a group: all tables for two pieces with two elements, and with three
for (const n of [2, 3]) for (let t = 0; t < n ** (n * n); t++) {
  const w = (a, b) => Math.floor(t / n ** (a * n + b)) % n, R = Array.from({ length: n }, (_, i) => i);
  if (!R.every((a) => R.every((b) => R.every((d) => (w(a, b) + w((a + b) % n, d)) % n === (w(b, d) + w(a, (b + d) % n)) % n)))) continue;
  const add = ([a, x], [b, y]) => [(a + b) % n, (x + y + w(a, b)) % n], all = R.flatMap((a) => R.map((x) => [a, x])), e = [0, (n - w(0, 0)) % n];
  assert(all.every((g) => `${add(g, e)}` === `${g}` && `${add(e, g)}` === `${g}` && all.some((h) => `${add(g, h)}` === `${e}`)));
}

// two digits from 0 to 2: 27 tables fit, nine for each s, and s decides whether 01 needs three or nine steps
{ const count = [0, 0, 0]; let fit = 0;
  for (let t = 0; t < 3 ** 9; t++) { const w = Array.from({ length: 9 }, (_, i) => Math.floor(t / 3 ** i) % 3); if (X.misfits(w).length) continue; fit++; const s = (w[0] + w[4] + w[7]) % 3; count[s]++; assert.equal(X.walk(w).length, s ? 9 : 3); }
  assert.equal(fit, 27); assert.deepEqual(count, [9, 9, 9]); const u = X.carries.usual;
  for (let i = 0; i < 9; i++) for (const k of [1, 2]) assert(X.misfits(u.map((v, j) => (j === i ? (v + k) % 3 : v))).length > 0);
  for (let t = 0; t < 27; t++) { const f = (a) => Math.floor(t / 3 ** (a % 3)) % 3; assert.equal(X.misfits(u.map((v, i) => { const a = Math.floor(i / 3), b = i % 3; return (v + f(a) + f(b) + 3 - f(a + b)) % 3; })).length, 0); } }
for (let a = 0; a < 10; a++) for (let b = 0; b < 10; b++) for (let k = 1; k < 10; k++) { const w = (x, y) => (c(x, y) + (x === a && y === b ? k : 0)) % 10, d = [1, 2].find((v) => v !== b); assert.notEqual((w(a, b) + w((a + b) % 10, d)) % 10, (w(b, d) + w(a, (b + d) % 10)) % 10); }

// the problems
{ let prod = 1; for (let k = 2; k <= 11; k++) prod *= k; assert.equal(prod - 1, 39916799); const j = (a, b) => a * b + a + b; let v = 1; for (let k = 2; k <= 10; k++) v = j(v, k); assert.equal(v, prod - 1); }
for (let k = 1; k < 7; k++) for (let t = 0; t < 5; t++) {
  let w = "b".repeat(k) + "a", n = 0;
  for (let at; (at = [...w].flatMap((_, i) => (w.startsWith("ba", i) ? [i] : []))).length; n++) { const i = at[rnd(at.length)]; w = `${w.slice(0, i)}aab${w.slice(i + 2)}`; }
  assert.equal(n, 2 ** k - 1); assert.equal(w, "a".repeat(2 ** k) + "b".repeat(k));
}
for (let n = 1; n < 14; n++) for (let t = 0; t < 5; t++) {
  let r = Array.from({ length: 21 }, (_, i) => (i === 10 ? n : 0)), k = 0;
  for (let h; (h = X.tooHigh(r, 2)).length; k++) r = X.push(r, h[rnd(h.length)]);
  const half = n >> 1; let want = 0; for (let i = 1; i <= half; i++) want += i * i;
  assert.equal(k, want); assert.deepEqual(r, r.map((_, i) => (Math.abs(i - 10) <= half && (n % 2 || i !== 10) ? 1 : 0)));
}
console.log("jordan-holder: all numbers agree");
