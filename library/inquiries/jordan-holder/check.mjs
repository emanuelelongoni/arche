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
const row = [2, 0, 1, 2, 1, 0];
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

// tables for two
const gcd = (a, b) => (b ? gcd(b, a % b) : a);
for (let a = 1; a < 40; a++) for (let b = 1; b < 40; b++) for (let c = 1; c < 40; c++) if ((a * b) % c === 0) { const d = (a * b) / c, x = gcd(a, c), y = a / x, z = c / x, w = b / z; assert(Number.isInteger(w) && y * w === d); }
const solve = (p) => X.choices(p, 0).flatMap((x) => X.choices(p, 0).flatMap((y) => X.choices(p, 1).flatMap((z) => X.choices(p, 1).filter((w) => X.fits(p, [x, y, z, w]).every(Boolean)).map((w) => [x, y, z, w]))));
assert.deepEqual(X.puzzles.map((p) => solve(p).length > 0), [true, true, false]); console.log("  tables:", X.puzzles.map((p) => solve(p).map((s) => s.join(" ")).join(" / ") || "none").join("; "));

// the carry
const c = (a, b) => (a + b > 9 ? 1 : 0);
for (let a = 0; a < 10; a++) for (let b = 0; b < 10; b++) for (let d = 0; d < 10; d++) { const l = c(a, b) + c((a + b) % 10, d); assert.equal(l, c(b, d) + c(a, (b + d) % 10)); assert.equal(l, Math.floor((a + b + d) / 10)); }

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
