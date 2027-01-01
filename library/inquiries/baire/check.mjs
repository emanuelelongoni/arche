// By numbers: what the pieces and the text say.
import assert from "node:assert/strict";
import * as X from "./math.js";
let seed = 5;
const rnd = () => (seed = (seed * 48271) % 2147483647) / 2147483647, int = (n) => Math.floor(rnd() * n);
const range = (n) => Array.from({ length: n }, (_, i) => i);
const words = (w) => (assert(typeof w === "string" && !/NaN|undefined|null|Infinity/.test(w), w), assert.equal((w.match(/\$/g) ?? []).length % 2, 0, w), w);

// the pen: the list of fractions begins as in the text; each of its rows is a row of the fraction
assert.deepEqual(X.fractions(8).map((f) => f.join("/")), ["0/1", "1/1", "1/2", "1/3", "2/3", "1/4", "3/4", "1/5"]);
for (const f of X.fractions(300)) for (const r of X.rowsOf(f)) {
  const v = range(40).reduce((s, k) => s * 10n + BigInt(r(k)), 0n), d = BigInt(f[0]) * 10n ** 40n - v * BigInt(f[1]);
  assert(d >= 0n && d <= BigInt(f[1]), f.join("/"));
}
assert.equal(X.rowsOf([1, 2]).length, 2);
assert.equal(X.rowsOf([5, 12]).length, 1);
assert.equal(X.rowsOf([9007199254740990, 9007199254740991])[0](0), 9);
// the boxes: at the last place the words say that the picture stops
assert.match(X.zoomWords("two", Array(X.DEEP).fill(0)), /stops/);
// the stick: six narrow cuts at the left, then a piece into every gap: two gaps are too narrow, and the words say so
{
  let l = X.firstPieces;
  for (let i = 0; i < 6; i++) l = X.lay(l, 0, 0.96);
  assert.equal(l.length, 8);
  const all = X.layAll(l, 0.96);
  assert.deepEqual([all.list.length, all.why, all.thin], [13, "some", 2]);
  assert.match(X.cutWords(all.list, false, all.why, all.thin), /2 gaps were too narrow/);
  assert.equal(X.layAll(X.firstPieces, 0.6).why, "");
}
// the first fraction that is left is the first one on the list with a row that begins like this
const LIST = X.fractions(3000), ROWS = LIST.map(X.rowsOf);
for (let g = 0; g < 400; g++) {
  const d = range(1 + int(4)).map(() => int(10)), i = ROWS.findIndex((rows) => rows.some((r) => d.every((x, k) => r(k) === x)));
  if (i >= 0) assert.equal(X.firstLeft(d).join("/"), LIST[i].join("/"), d.join(""));
}
// at each of my turns it is ruled out, and none comes back
for (let g = 0; g < 60; g++) {
  let d = [];
  for (let t = 0; t < 60; t++) {
    d.push(...range(1 + int(3)).map(() => (g % 3 ? int(10) : [0, 9, 5][(g / 3) % 3])));
    const [p, q] = X.firstLeft(d), r = X.reply("fraction", d);
    assert(r.length === 1 && r[0] >= 0 && r[0] <= 9);
    d = [...d, ...r];
    const [u, v] = X.firstLeft(d);
    assert(v > q || (v === q && u > p)), words(X.penWords("fraction", d, t + 1));
  }
}
// the number of the text: always 5, and I answer as in the piece
{
  const d = [];
  for (let n = 0; n < 4; n++) d.push(5), d.push(...X.reply("fraction", d));
  assert.equal(d.join(""), "51505150");
  assert(Math.abs(5150 / 9999 - 0.515051505150) < 1e-11);
}
{
  let d = "7071".split("").map(Number);
  d = [...d, ...X.reply("root", d)];
  assert(!"70710678118654752440".startsWith(d.join("")));
  // the digits of the root, asked for one at a time: the wrong digit is the right one plus 1
  const right = [];
  for (let k = 0; k < 400; k++) right.push((X.reply("root", right)[0] + 9) % 10);
  const s = right.reduce((v, x) => v * 10n + BigInt(x), 0n);
  const lim = 10n ** 800n / 2n;
  assert(s * s <= lim && (s + 1n) * (s + 1n) > lim);
}
for (const w in X.wishes) for (const n of [0, 1, 5]) words(X.penWords(w, [7, 3], n));

// ways out: thin sets have a way out from everywhere, the fourth has none after a 4
for (const k in X.sets) for (let g = 0; g < 200; g++) {
  const d = range(int(6)).map(() => int(10));
  words(X.zoomWords(k, d));
  const s = X.sets[k].state(d);
  if (s === "in") {
    let q = [...d];
    for (let i = 0; i < 4 && X.sets[k].state(q) === "in"; i++) q.push(k === "twins" ? (q.at(-1) ?? 0) : 7);
    assert(["out", "never"].includes(X.sets[k].state(q)) || (k === "twins" && !d.length), k);
  } else for (let x = 0; x < 10; x++) assert.equal(X.sets[k].state([...d, x]), s);
}

// plans: the rows of the text
assert(!X.followed("last", [1, 2, 1, 2, 1, 2, 1]).includes("yes"));
assert.equal(X.followed("last", [1, 2, 2, 1, 2, 1, 2]).filter((x) => x === "yes").length, 1);
assert.deepEqual(X.followed("all", [1, 2, 1, 2]), ["no", "yes", "no", "open"]);
for (const p in X.plans) for (let g = 0; g < 200; g++) {
  // a row that comes out of a game with the plan goes on as the plan says at each of my turns
  let d = [];
  const mine = []; // how long the row was before each of my turns
  while (d.length < 14) d.push(...range(1 + int(2)).map(() => int(10))), mine.push(d.length), d.push(...X.plans[p].says(d));
  const f = X.followed(p, d);
  assert(mine.every((j) => f[j - 1] === "yes"));
  words(X.planWords(p, d.slice(0, 14))), words(X.planWords(p, d.slice(0, int(3))));
}

// arrows: after my turn there is no chain, at least one ring more of each length 1, …, n, and arrows never clash
for (let g = 0; g < 200; g++) {
  let to = new Map();
  for (let n = 1; n < 5; n++) {
    for (let k = 0; k < 3; k++) {
      const a = 1 + int(60), b = 1 + int(60);
      if (!to.has(a) && ![...to.values()].includes(b)) to.set(a, b);
    }
    const old = new Map(to), count = (t) => X.walks(t).rings.reduce((c, r) => ((c[r.length] = (c[r.length] ?? 0) + 1), c), {}), before = count(old);
    to = X.myArrows(to, n, 400);
    for (const [a, b] of old) assert.equal(to.get(a), b);
    assert.equal(new Set(to.values()).size, to.size);
    const { rings, chains } = X.walks(to);
    assert(!chains.length && range(n).every((l) => (count(to)[l + 1] ?? 0) > (before[l + 1] ?? 0)) && range(n).every((i) => to.has(i + 1)));
    assert.equal(rings.flat().length, to.size), words(X.arrowWords(to));
  }
}
// the k-th root: k rings of the length n from one of the length nk
for (const [n, k] of [[1, 2], [3, 2], [2, 2], [4, 3], [6, 4]]) {
  const ring = range(n * k), step = (x, s) => (x + s) % (n * k), of = new Set(ring.map((x) => Math.min(...range(n * k).map((i) => step(x, i * k)))));
  assert.equal(of.size, k);
  for (const x of ring) assert.equal(new Set(range(50).map((i) => step(x, i * k))).size, n);
}

// digits and primes: symmetric, obliging, and partners keep the lines
assert(X.byDigits(1, 6) && X.byDigits(2, 6) && !X.byDigits(0, 6));
assert.deepEqual([X.firstPoints("digits", 0), X.firstPoints("primes", 0), X.firstPoints("digits", 1)], [[], [], [0]]);
const primes = X.firstPoints("primes", 40);
assert.deepEqual(primes.slice(0, 5), [5, 13, 17, 29, 37]);
for (const p of primes) for (const q of primes) if (p !== q) {
  assert.equal(X.bySquares(p, q), X.bySquares(q, p));
  if (q < 60) assert.equal(X.bySquares(p, q), range(q).some((x) => (x * x) % q === p % q));
}
for (let g = 0; g < 40; g++) {
  const U = [], W = [];
  for (let i = 0; i < 8; i++) (int(2) ? U : W).push(i);
  const z = 2 ** 9 + U.reduce((s, u) => s + 2 ** u, 0);
  assert(U.every((u) => X.byDigits(z, u)) && !W.some((w) => X.byDigits(z, w)));
}
let none = 0;
for (let g = 0; g < 60; g++) {
  const pairs = [];
  while (pairs.length < 7) {
    const k = int(2), side = ["digits", "primes"][k], x = X.firstPoints(side, 12).filter((p) => !pairs.some((q) => q[k] === p))[int(5)], y = X.partner(pairs, side, x);
    if (y === null) { none++; break; }
    pairs.push(k ? [y, x] : [x, y]);
  }
  for (const [a, p] of pairs) for (const [b, q] of pairs) if (a !== b) assert.equal(X.byDigits(a, b), X.bySquares(p, q));
}
console.log(`   partners: ${none} of 60 games met a partner above the bound`);

// the series: what is added is x^(m+1) times a polynomial, so the coefficients up to x^m stay as they are
{
  const { at, wt } = X.points(400), m = 2, s = at.map((x) => 0.3 * x - 0.2 * x * x);
  const added = (f, eps) => {
    const r = X.follow(at, wt, s, f, m, eps, 60), free = r.m - m, far = at.map((x, i) => [x, (r.sum[i] - s[i]) / x ** (m + 1)]).filter(([x]) => x > 0.2);
    // a polynomial with `free` coefficients is known from `free` of its points
    const on = range(free).map((k) => far[Math.round(((k + 0.5) * (far.length - 1)) / free)]);
    for (const [x, y] of far) {
      const z = on.reduce((a, [u, v], i) => a + on.reduce((p, [t], j) => (i === j ? p : (p * (x - t)) / (u - t)), v), 0);
      assert(Math.abs(y - z) < 1e-6, `the powers up to ${m} were touched: ${y} ${z}`);
    }
    return r.m;
  };
  assert.equal(added(at.map((x, i) => s[i] + x ** 3 - 2 * x ** 4 + x ** 6), 1e-9), 6);
  const last = added(at.map((x) => x), 0.1);
  assert(last > 4 && last < 20, `${last}`);
}
// the sums come within the margin; the same with more points
{
  const run = (n) => {
    const { at, wt } = X.points(n);
    assert(Math.abs(at.reduce((a, x, i) => a + wt[i] * x ** 3, 0) - 1 / 4) < 1e-12);
    let s = at.map(() => 0), m = 0;
    const out = [];
    for (const h of [[0.5, 0.8, 0.3, -0.4, 0], [-0.6, 0.2, 0.7, -0.2, 0.5], [0.3, -0.5, 0.4, 0.8, -0.6]]) {
      const c = X.curve(h);
      assert(c(0) === 0 && h.every((y, i) => Math.abs(c((i + 1) / 5) - y) < 1e-9));
      const f = at.map(c), r = X.follow(at, wt, s, f, m, X.EPS, X.MOST);
      assert(r && r.m > m && r.sum.every((v, i) => Math.abs(v - f[i]) <= X.EPS));
      out.push([m + 1, r.m]), (s = r.sum), (m = r.m), words(X.seriesWords(out));
    }
    return out;
  };
  const a = run(2400), b = run(3600);
  a.forEach((x, i) => assert(Math.abs(x[1] - b[i][1]) <= 0.02 * x[1] + 1, `${a} ${b}`));
  console.log(`   the powers for three curves: ${a.map((x) => x.join(" to ")).join(", ")}`);
}
// curves that jump between the heights 1 and -1: whatever is accepted holds at both ends too
{
  const { at, wt } = X.points(2400), out = [];
  let s = at.map(() => 0), m = 0;
  for (const h of [1, -1, 1, -1]) {
    const f = at.map(X.curve(Array(5).fill(h))), r = X.follow(at, wt, s, f, m, X.EPS, X.MOST);
    if (!r) { out.push("not found"); break; }
    assert(at[0] === 0 && at.at(-1) === 1 && Math.abs(r.sum.at(-1) - h) <= X.EPS && r.sum[0] === 0);
    assert(r.sum.every((v, i) => Math.abs(v - f[i]) <= X.EPS));
    out.push(r.m), (s = r.sum), (m = r.m);
  }
  console.log(`   the last powers for curves that jump: ${out.join(", ")}`);
}
words(X.seriesWords([], true)), words(X.seriesWords([]));

// the stick: one gap fewer than pieces, no gap closes, no piece touches another
{
  let l = X.firstPieces;
  for (let i = 0; i < 40; i++) {
    l = X.lay(l, int(l.length - 1), rnd() < 0.5 ? 0.6 : 0.96);
    assert(X.gaps(l).length === l.length - 1 && X.gaps(l).every(([a, b]) => b > a)), words(X.cutWords(l));
  }
  words(X.cutWords(l, true)), words(X.cutWords(l, false, "narrow")), words(X.cutWords(l, false, "full"));
  for (let i = 0, k = X.firstPieces; i < 40; i++) (k = X.lay(k, 0, 0.96)), assert(X.gaps(k).every(([a, b]) => b > a));
}
