// By numbers: what the pieces and the text say.
import assert from "node:assert/strict";
import * as X from "./math.js";
let seed = 7;
const rnd = () => (seed = (seed * 48271) % 2147483647) / 2147483647, int = (n) => Math.floor(rnd() * n);
const range = (n) => Array.from({ length: n }, (_, i) => i);
const words = (w) => (assert(typeof w === "string" && !/NaN|undefined|null|Infinity/.test(w), w), assert.equal((w.match(/\$/g) ?? []).length % 2, 0, w), w);
const key = (h) => h.join();

// the cards: counts, rests, rings, positions without one before
assert.equal(X.partitions(10).length, 42), assert.equal(X.partitions(8).length, 22);
{
  const p = [1];
  for (let part = 1; part <= 55; part++) for (let n = part; n <= 55; n++) p[n] = (p[n] ?? 0) + (p[n - part] ?? 0);
  assert.equal(p[55], 451276);
}
const choose = (n, r) => (r ? (choose(n, r - 1) * (n - r + 1)) / r : 1);
for (let n = 1; n <= 16; n++) {
  const all = X.partitions(n), reached = new Set(all.map((h) => key(X.move(h)))), rings = new Map();
  let k = 0, longest = 0;
  while (((k + 1) * (k + 2)) / 2 <= n) k++;
  const r = n - (k * (k + 1)) / 2;
  for (const h of all) {
    assert.equal(X.canBefore(h), reached.has(key(h)));
    const f = X.future(h), ring = f.way.slice(f.tail);
    longest = Math.max(longest, f.tail);
    rings.set(ring.map(key).sort()[0], f.ring);
    // the law: k full levels and r cards on the next
    for (const q of ring) {
      const c = X.cardsOf(q), on = (d) => c.filter(([i, j]) => i + j - 1 === d).length;
      for (let d = 1; d <= k; d++) assert.equal(on(d), d);
      assert.equal(on(k + 1), r);
    }
    words(X.mapWords(h)), words(X.heapWords(f.way)), words(X.heapWords([...f.way, X.move(f.way.at(-1))]));
    // the board is the same move, no level changes in a turn, and the sum falls exactly if the heaps are out of order
    const t = X.turn(X.cardsOf(h)), d = X.fall(t);
    assert.deepEqual(X.heapsOf(d), X.move(h));
    assert.equal(new Set(d.map(key)).size, n), assert.equal(new Set(t.map(key)).size, n);
    const on = ([i, j]) => i + j - 1;
    X.cardsOf(h).forEach((c, m) => assert(on(t[m]) === on(c) && on(d[m]) <= on(t[m])));
    const row = X.heapsOf(t), order = row.every((x, i) => !i || row[i - 1] >= x);
    assert(order ? X.levels(d) === X.levels(t) : X.levels(d) < X.levels(t));
    words(X.boardWords(t, true)), words(X.boardWords(d, false, X.levels(t)));
  }
  assert.equal(rings.size === 1, r === 0 || r === 1 || r === k, `${n}`);
  assert.equal([...rings.values()].reduce((a, b) => a + b, 0), choose(k + 1, r));
  if (!r) assert.equal(longest, k * (k - 1)), assert.deepEqual(X.future([n]).way.at(-1), range(k).map((i) => k - i));
  if (n === 8) assert.deepEqual([...rings.values()].sort(), [2, 4]);
}
assert.equal(X.future([3, 3, 2, 1, 1]).tail, 12);
assert.deepEqual(X.future([4, 3, 1]).way.map(key), ["4,3,1", "3,3,2", "3,2,2,1", "4,2,1,1"]);
assert.deepEqual(X.future([4, 2, 2]).way.map(key), ["4,2,2", "3,3,1,1"]);
for (const n of [6, 7, 8, 9, 10]) {
  const m = X.mapOf(n);
  assert.equal(m.points.length, X.partitions(n).length);
  assert.equal(new Set(m.points.map((p) => `${p.x},${p.depth}`)).size, m.points.length);
  for (const p of m.points) assert(p.ring ? p.depth === 0 && p.next.ring : p.next.depth === p.depth - 1);
}
// without sorting: ten cards end at 4, 3, 2, 1 in this order
for (let g = 0; g < 300; g++) {
  let h = [], left = 10;
  while (left) h.push(1 + int(left)), (left -= h.at(-1));
  for (let i = 0; i < 40; i++) h = [h.length, ...h.map((x) => x - 1)].filter(Boolean);
  assert.equal(key(h), "4,3,2,1");
}

// the dough: the places of the text, and which fractions come back
const walk = (p, q) => {
  const w = [[p, q]];
  for (;;) {
    const f = X.fold(w.at(-1)), i = w.findIndex(([a]) => a === f[0]);
    if (i >= 0) return { w: w.map(([a]) => a), tail: i, ring: w.length - i };
    w.push(f);
  }
};
assert.deepEqual(walk(2, 5).w, [2, 4]), assert.deepEqual(walk(1, 3).w, [1, 2]), assert.deepEqual(walk(1, 7).w, [1, 2, 4, 6]), assert.deepEqual(walk(3, 8).w, [3, 6, 4, 8, 0]);
for (let q = 1; q < 80; q++) for (let p = 0; p <= q; p++) if (X.gcd(p, q) === 1) assert.equal(walk(p, q).tail === 0, q % 2 === 1 && p % 2 === 0, `${p}/${q}`);
for (let g = 0; g < 200; g++) {
  const q = 2 + int(40), way = [[int(q + 1), q]];
  for (let i = 0; i < 12; i++) words(X.doughWords(way)), way.push(X.fold(way.at(-1)));
}
// diaries: every row has its piece, stretched over the whole strip, and the raisin of the repeated row
for (let n = 1; n <= 9; n++) {
  const seen = new Set(), back = new Set();
  for (let v = 0; v < 2 ** n; v++) {
    const word = range(n).map((i) => ((v >> i) & 1 ? "R" : "L")).join(""), { left, parts, turned } = X.pieceOf(word);
    seen.add(left);
    // a place inside the piece keeps the diary, and its ends go to the ends
    let x = [(3 * left + 1), 3 * parts], ends = [[left, parts], [left + 1, parts]];
    for (const c of word) assert.equal(X.letter(x), c), (x = X.fold(x)), (ends = ends.map(X.fold));
    assert.equal(x[0] / x[1], turned ? 2 / 3 : 1 / 3);
    assert.deepEqual(ends.map(([a, b]) => a / b), turned ? [1, 0] : [0, 1]);
    const r = X.ringPlace(word);
    let y = r;
    for (const c of word) assert(X.letter(y) === c), (y = X.fold(y));
    assert.deepEqual(y, r), back.add(X.frac(r)), words(X.diaryWords(word));
  }
  assert.equal(seen.size, 2 ** n), assert.equal(back.size, 2 ** n);
}
assert.equal(X.frac(X.ringPlace("LRR")), X.frac([2, 7])), assert.equal(X.frac(X.ringPlace("LR")), X.frac([2, 5]));
assert.deepEqual(walk(2, 7).w, [2, 4, 6]), assert.deepEqual(walk(2, 9).w, [2, 4, 8]);
// rings of every length: n - 1 letters L and one R
for (let n = 1; n <= 40; n++) {
  let x = X.ringPlace("L".repeat(n - 1) + "R");
  const from = x[0];
  let k = 0;
  do (x = X.fold(x)), k++; while (x[0] !== from);
  assert.equal(k, n);
}
// the heaps in any order, places with different denominators, words that are too long, and small numbers
assert.deepEqual([X.future([1, 3, 4]).tail, X.canBefore([1, 3, 4]), X.canBefore([1, 1, 2, 3, 3])], [0, true, false]);
assert(!X.doughWords([[1, 2], [1, 1]]).includes("rests")), assert(X.doughWords([[1, 3], [4, 6], [2, 3]]).includes("rests"));
{
  const x = [5366666666666667, 8050000000000000]; // two places that a rounded product cannot tell apart
  assert(!X.doughWords([x, X.fold(x)]).includes("rests"));
}
assert.match(X.listWords(0, X.next(X.lists.add.of, 27n) === null), /without a step/);
assert.throws(() => X.pieceOf("L".repeat(53))), assert.throws(() => X.ringPlace("")), assert.equal(X.T(2 ** -60), 2 ** -59);
// the late places of L R LL RR LLL RRR ...
{
  let w = "";
  for (let k = 1; k <= 40; k++) w += "L".repeat(k) + "R".repeat(k);
  const val = (s) => { const { left, parts } = X.pieceOf(s); return left / parts; };
  const late = [0, 2 / 3, ...range(30).map((j) => 2 / 3 / 2 ** j)];
  for (let j = 1, y = 0; j < 30; j++) (y = 1 - y / 2), late.push(y);
  for (let i = w.length - 700; i < w.length - 80; i++) assert(late.some((a) => Math.abs(a - val(w.slice(i, i + 30))) < 2 ** -20), `${i}`);
  const close = (a) => range(600).some((i) => Math.abs(a - val(w.slice(w.length - 700 + i, w.length - 670 + i))) < 2 ** -20);
  for (const a of [1 / 3, 1 / 6, 1 / 12, 1, 1 / 2, 3 / 4, 5 / 8]) assert(close(a), `${a}`);
}
// the machine: from k/2^60 one comes to 0
for (let g = 0; g < 100; g++) {
  const q = 2n ** 60n;
  let p = BigInt(int(2 ** 30)) * 2n ** 30n + BigInt(int(2 ** 30));
  for (let i = 0; i < 61; i++) p = 2n * p <= q ? 2n * p : 2n * q - 2n * p;
  assert.equal(p, 0n);
}
// how long the knowledge of 1/1000 lasts: ten folds, or eleven
for (let g = 0; g < 3000; g++) {
  let a = rnd() * 0.999, b = a + 0.001, n = 0;
  while (b - a < 1 - 1e-9) (([a, b] = a <= 0.5 && b >= 0.5 ? [Math.min(X.T(a), X.T(b)), 1] : [X.T(a), X.T(b)].sort((x, y) => x - y)), n++);
  assert(n <= 11 && n >= 10), (globalThis.most = Math.max(globalThis.most ?? 0, n));
}
console.log(`   from 1/1000 to the whole strip: at most ${globalThis.most} folds`);
// the same for 1e-10: 34 or 35 folds
for (const [from, want] of [[0, 34], [0.5 - 5e-11, 35], ...range(300).map(() => [rnd() * 0.999, 0])]) {
  let a = from, b = a + 1e-10, n = 0;
  while (b - a < 1) (([a, b] = a <= 0.5 && b >= 0.5 ? [Math.min(X.T(a), X.T(b)), 1] : [X.T(a), X.T(b)].sort((x, y) => x - y)), n++);
  assert(want ? n === want : n === 34 || n === 35, `${from} ${n}`);
}
// seven folds are not enough for every piece of 1/100
{
  let a = [495, 1000], b = [505, 1000], n = 1;
  a = X.fold(a), b = [1000, 1000];
  for (; n < 7; n++) (a = X.fold(a)), (b = X.fold(b));
  assert.deepEqual([a[0], b[0]], [640, 0]);
}
// the shadow, exactly: never farther than one push
for (let g = 0; g < 400; g++) {
  const e = [2, 5, 10][g % 3], ys = [int(101)];
  for (let i = 0; i < 60; i++) ys.push(X.pushed(ys.at(-1), g % 4 === 3 ? int(2 * e + 1) - e : [e, -e, 0][int(3)]));
  const xs = X.shadow(ys);
  xs.slice(1).forEach(([a, q], i) => {
    const [b, r] = xs[i], t = 2n * b <= 100n * r ? 2n * b : 200n * r - 2n * b;
    assert(r === 2n * q && t === a * 2n);
  });
  assert(X.gap(ys, xs) <= 10 * e && xs.every(([a, q]) => a >= 0n && a <= 100n * q)), words(X.pushWords(ys, e)), words(X.pushWords(ys.slice(0, 1), e));
}
{
  // without a push the way of 30 hundredths is exact, and the shadow is the raisin itself
  const ys = [30];
  for (let i = 0; i < 60; i++) ys.push(X.pushed(ys.at(-1), 0));
  assert.deepEqual(ys.slice(0, 5), [30, 60, 80, 40, 80]), assert.deepEqual(ys.slice(-2).sort(), [40, 80]), assert.equal(X.gap(ys, X.shadow(ys)), 0);
  const zs = [2];
  for (let i = 0; i < 51; i++) zs.push(X.pushed(zs.at(-1), -2));
  assert(X.gap(zs, X.shadow(zs)) <= 20);
}
assert(2 ** 33 < 1e10 && 2 ** 34 > 1e10 && 2 ** 100 < 1e31 && 2 ** 100 > 1e30 && 15 * 10 ** 10 === 150e9);

// halving and tripling
const run = (n, odd) => { const w = [n]; while (w.at(-1) !== 1 && w.length < 500) w.push(w.at(-1) % 2 ? odd(w.at(-1)) : w.at(-1) / 2); return w; };
assert.deepEqual(run(7, (n) => 3 * n + 1), [7, 22, 11, 34, 17, 52, 26, 13, 40, 20, 10, 5, 16, 8, 4, 2, 1]);
assert.equal(run(27, (n) => 3 * n + 1).length - 1, 111), assert.equal(Math.max(...run(27, (n) => 3 * n + 1)), 9232);
const C = (n) => (n % 2n ? (3n * n + 1n) / 2n : n / 2n);
for (let n = 2n ** 1000n - 1n, i = 0; i < 1000; i++) assert(n % 2n === 1n), (n = C(n));
for (let k = 1; k <= 10; k++) {
  const seen = new Set(range(2 ** k).map((i) => { let n = BigInt(i + 1), w = ""; for (let j = 0; j < k; j++) (w += n % 2n), (n = C(n)); return w; }));
  assert.equal(seen.size, 2 ** k);
}
for (let n = 1; n <= 2000; n++) {
  assert.equal(run(n, (m) => m + 1).at(-1), 1);
  let m = n;
  for (let i = 0; i < 600 && m !== 3; i++) m = m % 2 ? 3 * m + 3 : m / 2;
  assert.equal(m, 3);
}
assert.deepEqual([5, 14, 7, 20, 10].map((n) => (n % 2 ? 3 * n - 1 : n / 2)), [14, 7, 20, 10, 5]);

// lists of fractions
const runs = (of, n, most = 1e5) => { for (let i = 0; i < most; i++) { const s = X.next(of, n); if (!s) return n; n = s.n; } };
for (let a = 0; a < 7; a++) for (let b = 0; b < 7; b++) {
  const n = 2n ** BigInt(a) * 3n ** BigInt(b);
  assert.equal(runs(X.lists.add.of, n), 3n ** BigInt(a + b));
  assert.equal(runs(X.lists.least.of, n), 5n ** BigInt(Math.min(a, b)));
  assert.equal(runs(X.lists.times.of, n), 5n ** BigInt(a * b));
  words(X.product(n));
}
for (let a = 0; a < 7; a++) for (let b = 0; b < 7; b++) assert.equal(runs([[14, 5], [5, 21], [1, 7]], 5n * 2n ** BigInt(a) * 3n ** BigInt(b)), 2n ** BigInt(a + b + 1));
for (let a = 0; a < 12; a++) assert.equal(runs([[1, 4], [3, 2]], 2n ** BigInt(a)), a % 2 ? 3n : 1n);
{
  let n = 2n;
  const at = [];
  for (let i = 1; i <= 8102; i++) {
    n = X.next(X.lists.primes.of, n).n;
    const e = X.powerOf2(n);
    if (e) at.push([i, e]);
    assert.equal(X.factors(n).reduce((s, [p, k]) => s * BigInt(p) ** BigInt(k), 1n), n);
  }
  assert.deepEqual(at, [[19, 2], [69, 3], [281, 5], [710, 7], [2375, 11], [3893, 13], [8102, 17]]);
}
assert.equal(X.powerOf2(1n), 0), assert.equal(X.powerOf2(62n), 0), assert.equal(X.powerOf2(64n), 6), assert.throws(() => X.product(62n));
assert.equal(X.next([[2, 4]], 2n).n, 1n), assert(X.canBefore([]));
for (const w of [[0, false], [1, false], [7, true], [0, true], [30, false, [2]], [0, false, []]]) words(X.listWords(...w));

// the four problems
assert(2 / 256 < 1 / 100 && 2 / 128 > 1 / 100);
