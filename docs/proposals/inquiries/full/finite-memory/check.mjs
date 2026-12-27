// By numbers: what the pieces and the text say.
import assert from "node:assert/strict";
import fs from "node:fs";
import * as X from "./math.js";
const text = fs.readFileSync(new URL("./text.md", import.meta.url), "utf8");
const says = (s) => assert(text.includes(s), `the text no longer says: ${s}`);
const range = (n) => Array.from({ length: n }, (_, i) => i);
let seed = 4711;
const any = (n) => ((seed = (seed * 48271) % 2147483647), seed % n);
const all = X.words("01", 10), back = (w) => [...w].reverse().join("");
const agree = (m, f, list = all) => list.forEach((w) => assert.equal(X.says(m, w), !!f(w), w));
const chance = (n, letters = "ab") => ({ n, start: any(n), yes: range(n).filter(() => any(2)), go: Object.fromEntries([...letters].map((l) => [l, range(n).map(() => any(n))])) });
const chanceLuck = (n) => ({ n, start: range(n).filter(() => any(3) === 0), yes: range(n).filter(() => any(3) === 0), go: Object.fromEntries(["a", "b"].map((l) => [l, range(n).map(() => range(n).filter(() => any(3) === 0))])) });
const accepts = (m, w) => [...w].reduce((s, l) => X.step(m, s, l), m.start).some((q) => m.yes.includes(q));

// ---- remainders ----
const three = X.remainder(3), five = X.remainder(5);
agree(three, (w) => X.value(w) % 3 === 0);
agree(X.beside(three, five), (w) => X.value(w) % 15 === 0);
agree(X.beside(three, five, (x, y) => x || y), (w) => X.value(w) % 3 === 0 || X.value(w) % 5 === 0);
agree(X.other(three), (w) => X.value(w) % 3);
assert(range(2000).every((k) => X.beside(three, five).n === 15) && 2 ** 10 % 3 !== 0);

// ---- futures ----
agree(X.six, (w) => X.value(back(w)) % 3 === 0);
assert.equal(X.reached(X.six).n, 6);
assert.equal(X.smallest(X.six).n, 3);
const name = (r, e) => 2 * r + e - 1;
for (const [p, q] of [[name(1, 1), name(2, 2)], [name(1, 2), name(2, 1)], [name(0, 1), name(0, 2)]]) assert.equal(X.apart(X.six, p, q), null);
// the piece: three digits are enough to see every difference
for (const p of range(6)) for (const q of range(6)) assert.equal(X.apart(X.six, p, q) === null, X.words("01", 3).every((w) => X.says({ ...X.six, start: p }, w) === X.says({ ...X.six, start: q }, w)));
for (let m = 1; m < 60; m += 2) assert.equal(X.smallest(X.remainder(m)).n, m);
assert.equal(X.smallest(X.remainder(1001)).n, 1001);
assert.equal(X.smallest(X.remainder(4)).n, 3);
// the number of futures, counted by words, is the size of the smallest machine
const ab = X.words("ab", 6), short = X.words("ab", 4);
for (let run = 0; run < 60; run++) {
  const m = chance(1 + any(5));
  assert.equal(new Set(ab.map((u) => short.map((v) => +X.says(m, u + v)).join(""))).size, X.smallest(m).n);
}

// ---- luck ----
for (const k of [1, 2, 3, 4, 5]) {
  const h = X.honest(X.fromEnd(k));
  assert.equal(h.n, 2 ** k);
  assert.equal(X.smallest(h).n, 2 ** k);
  X.words("ab", 8).forEach((w) => assert.equal(X.says(h, w), w.length >= k && w.at(-k) === "a"));
}
{
  const m = { n: 2, start: [0], yes: [1], go: { a: [[0, 1], []] } };
  assert(accepts(m, "a") && accepts({ ...m, yes: [0] }, "a"));
}
for (let run = 0; run < 200; run++) {
  const m = chanceLuck(1 + any(4)), h = X.honest(m), t = X.honest(X.turned(m)), tt = X.honest(X.turned(X.lucky(t)));
  assert(h.n <= 2 ** m.n);
  ab.forEach((w) => (assert.equal(accepts(m, w), X.says(h, w)), assert.equal(X.says(t, back(w)), X.says(h, w)), assert.equal(X.says(tt, w), X.says(h, w))));
  assert.equal(tt.n, X.smallest(h).n);
  const once = X.honest(X.turned(X.lucky(X.reached(h))));
  assert.equal(once.n, X.smallest(once).n);
}

// ---- sums ----
const columns = (rows) => { const l = Math.max(...rows.map((r) => X.units(r).length)); return range(l).map((i) => rows.map((r) => X.units(r)[i] ?? "0").join("")); };
for (let x = 0; x < 20; x++) for (let y = 0; y < 20; y++) for (let z = 0; z < 45; z++) for (const more of [0, 2]) assert.equal(X.says(X.sum, [...columns([x, y, z]), ...range(more).map(() => "000")]), x + y === z);
{
  const m = X.coins(3, 7), h = X.honest(m), can = (n) => range(1 + Math.floor(n / 7)).some((y) => (n - 7 * y) % 3 === 0);
  assert.deepEqual([m.n, h.n, X.smallest(h).n, m.yes], [10, 16, 9, [0]]);
  says("ten notes are enough"), says("only $16$ occur"), says("nine are left");
  for (let n = 0; n < 5000; n++) for (const more of ["", "00"]) assert.equal(X.says(h, X.units(n) + more), can(n));
  assert(!can(11));
  // at least 12, the units first: the note is the comparison of the digits so far with 12, up to four digits
  const go = { 0: [], 1: [] }, notes = [""], at = { "": 0 };
  for (let i = 0; i < notes.length; i++) for (const d of ["0", "1"]) {
    const s = notes[i], t = s.length < 4 ? s + d : s.slice(0, 4) + (s[4] === "1" || d === "1" ? "1" : "0");
    if (!(t in at)) (at[t] = notes.length), notes.push(t);
    go[d][i] = at[t];
  }
  const large = { n: notes.length, start: 0, yes: range(notes.length).filter((i) => X.value(back(notes[i])) >= 12), go };
  for (let n = 0; n < 500; n++) assert.equal(X.says(large, X.units(n)), n >= 12);
  assert.equal(X.reached(X.beside(large, X.other(h))).yes.length, 0);
}
// "there is": the last row struck out. x = y + y has a y longer than nothing, y = x + 5 one that is longer than x
{
  const exists = (m, struck) => {
    const go = {};
    for (const l in m.go) (go[struck(l)] ??= range(m.n).map(() => [])).forEach((s, q) => s.push(m.go[l][q]));
    let yes = [...m.yes];
    const nought = Object.keys(go).find((l) => /^0*$/.test(l));
    for (let old = -1; old !== yes.length; ) (old = yes.length), (yes = range(m.n).filter((q) => yes.includes(q) || go[nought][q].some((p) => yes.includes(p))));
    return X.honest({ n: m.n, start: [m.start], yes, go });
  };
  // there is z with x + y = z: always. Without the new list of yes it would fail for 1 + 1
  const m = exists(X.sum, (l) => l.slice(0, 2));
  for (let x = 0; x < 20; x++) for (let y = 0; y < 20; y++) assert(X.says(m, columns([x, y])));
  assert(!X.says(X.honest({ ...X.lucky(X.sum), go: Object.fromEntries(["00", "01", "10", "11"].map((l) => [l, range(3).map((q) => [0, 1].map((z) => X.sum.go[l + z][q]))])) }), ["01", "01"].map(() => "11").slice(0, 1)));
  // there is y with x + y = z: x is at most z
  const le = exists(X.sum, (l) => l[0] + l[2]);
  for (let x = 0; x < 20; x++) for (let z = 0; z < 20; z++) assert.equal(X.says(le, columns([x, z])), x <= z);
}

// ---- tables ----
{
  const t = X.maps(three);
  assert.equal(t.length, 6);
  assert.deepEqual(t.map((x) => x.word).sort(), ["", "0", "01", "010", "1", "10"]);
  assert(t.every((x) => new Set(x.to).size === 3));
  assert.deepEqual([X.map(three, "0"), X.map(three, "1")], [[0, 2, 1], [1, 0, 2]]);
  assert(X.says(three, "11") && !X.says(three, "101"));
}
for (let run = 0; run < 40; run++) {
  const m = X.smallest(chance(1 + any(4))), list = X.words("ab", 3), t = X.maps(m);
  assert(t.length <= m.n ** m.n);
  for (const w of list) for (const v of list) assert.equal(X.map(m, w).join() === X.map(m, v).join(), short.every((x) => short.every((y) => X.says(m, x + w + y) === X.says(m, x + v + y))));
}
for (const n of [2, 3, 4, 5, 6]) assert.equal(X.reset(X.ring(n)).length, (n - 1) ** 2);
assert.equal(X.reset(three), null);
for (let run = 0; run < 200; run++) {
  const n = 2 + any(5), m = chance(n), r = X.reset(m), pairs = range(n).every((p) => range(p).every((q) => {
    const line = [[p, q]], seen = new Set();
    for (const [a, b] of line) { if (a === b) return true; for (const l in m.go) { const k = [m.go[l][a], m.go[l][b]]; if (!seen.has(k.join())) seen.add(k.join()), line.push(k); } }
    return false;
  }));
  assert.equal(r !== null, pairs);
  if (r !== null) assert(r.length <= ((n - 1) * n * (n - 1)) / 2);
}
// walking back: the same table, the same future
for (let run = 0; run < 60; run++) {
  const n = 1 + any(3), m = { n, start: 0, yes: range(n).filter(() => any(2)), go: Object.fromEntries(["a", "b"].map((l) => [l, range(n).map(() => [any(n), any(2) ? 1 : -1])])) };
  const ok = (w) => { const q = X.wander(m, w); return q !== null && m.yes.includes(q); }, kinds = {};
  for (const u of ab.slice(1)) {
    const f = short.map((v) => +ok(u + v)).join("");
    assert.equal((kinds[X.table(m, u).join()] ??= f), f);
  }
  assert(Object.keys(kinds).length <= (n + 1) ** (n + 1));
}

// ---- cutting ----
for (let run = 0; run < 200; run++) {
  const m = chance(1 + any(4));
  for (const w of ab.filter((w) => w.length >= m.n && X.says(m, w))) {
    const cuts = range(m.n).flatMap((i) => range(m.n + 1).filter((j) => j > i).map((j) => [i, j]));
    assert(cuts.some((c) => [0, 1, 2, 3, 5].every((k) => X.says(m, X.repeat(w, c, k)))));
  }
}
{
  // the piece: for each circle some number of times makes the machine wrong
  const src = fs.readFileSync(new URL("./pieces.js", import.meta.url), "utf8"), of = (k) => { const [, w, c] = src.match(new RegExp(`${k}: \\{ word: "(\\w+)", cuts: (\\[.*\\]) \\}`)); return [w, JSON.parse(c)]; };
  for (const [k, right] of [["blocks", X.twoBlocks], ["primes", (w) => X.isPrime(X.value(w))]]) {
    const [w, cuts] = of(k);
    assert(right(w) && cuts.every(([i, j]) => i < j && j <= 4 && range(6).some((n) => !right(X.repeat(w, [i, j], n)))), k);
  }
  const [w, cuts] = of("third");
  assert(cuts.every((c) => range(9).every((n) => X.third(X.repeat(w, c, n)))));
}
for (const w of X.words("cab", 7).filter((w) => w && X.third(w))) {
  const c = w.split("c").length - 1, y = c === 2 ? 2 : 1;
  assert(range(6).every((k) => X.third(X.repeat(w, [0, y], k))));
}
// the p-fold circle: the same remainder on division by p
for (const n of [1, 2, 3, 4]) for (let p = 2 ** n + 1; p < 200; p++) if (X.isPrime(p)) {
  const w = p.toString(2);
  assert(w.length > n);
  for (let j = 1; j <= n; j++) for (let i = 0; i < j; i++) { const v = BigInt(`0b${X.repeat(w, [i, j], p)}`); assert(v % BigInt(p) === 0n && v > BigInt(p)); }
}

// ---- finite lists ----
for (let run = 0; run < 400; run++) {
  const m = chance(2 + any(9)), p = any(m.n), q = any(m.n), w = X.apart(m, p, q);
  if (w !== null) assert(w.length <= m.n - 2);
  assert.equal(w === null, X.rounds(m).at(-1)[p] === X.rounds(m).at(-1)[q]);
}
assert.equal(X.minimalPrimes.length, 26);
assert(X.minimalPrimes.every((n) => X.isPrime(n) && !X.shorter(String(n)).length));
for (let n = 2; n < 1e6; n++) if (X.isPrime(n)) {
  const s = String(n);
  assert(X.minimalPrimes.some((u) => X.inside(String(u), s)), s);
}
for (const n of X.minimalPrimes) says(`${n}`);
assert(X.starts.every((n) => X.isPrime(n) && X.shorter(String(n)).length));

// ---- the problems ----
{
  const lost = 6, go = { "(": [1, 2, 3, 4, 5, lost, lost], ")": [lost, 0, 1, 2, 3, 4, lost] }, m = { n: 7, start: 0, yes: [0], go };
  assert.equal(X.smallest(m).n, 7);
  const n01 = (w, s) => [...w].filter((_, i) => w.slice(i, i + 2) === s).length;
  // the note: nothing yet, or the first and the last letter
  const k = { n: 5, start: 0, yes: [0, 1, 4], go: { 0: [1, 1, 1, 3, 3], 1: [4, 2, 2, 4, 4] } };
  agree(k, (w) => n01(w, "01") === n01(w, "10"));
  assert.equal(X.smallest(k).n, 5);
  for (let run = 0; run < 60; run++) {
    const m = chance(1 + any(4));
    for (const u of short) {
      let set = m.yes;
      for (const _ of u) set = range(m.n).filter((q) => Object.values(m.go).some((g) => set.includes(g[q])));
      assert.equal(set.includes(X.read(m, u)), X.words("ab", u.length).some((v) => v.length === u.length && X.says(m, u + v)));
    }
  }
  const x = range(11).map((n) => all.filter((w) => w.length === n && X.says(three, w)).length);
  assert.deepEqual(x.slice(0, 8), [1, 1, 2, 3, 6, 11, 22, 43]);
  for (let n = 0; n + 3 < 11; n++) assert.equal(x[n + 3], 2 * x[n + 2] + x[n + 1] - 2 * x[n]);
}
