// By numbers: what the pieces and the text say.
import assert from "node:assert/strict";
import * as X from "./math.js";
const eq = assert.deepEqual, upto = (n) => Array.from({ length: n }, (_, i) => i);
const gcd = (a, b) => (b ? gcd(b, a % b) : a);

// the clerk
eq(4738 * 629, 2980202);
eq([X.toOne(4738), X.toOne(629), X.toOne(32), X.toOne(2980202)], [4, 8, 5, 5]);
eq([X.digitSum([4, 7, 3, 8]), X.digitSum([6, 2, 9]), X.digitSum([2, 9, 8, 0, 2, 0, 2])], [22, 17, 23]);
eq(X.alternating(629), 13), eq(629, 57 * 11 + 2);
for (let n = 1; n < 5000; n++) {
  const d = [...String(n)].map(Number);
  eq(X.left(X.digitSum(d), 9), n % 9), eq(X.left(X.alternating(n), 11), n % 11);
  for (let i = 0; i + 1 < d.length; i++) if (d[i] !== d[i + 1]) {
    const e = [...d];
    [e[i], e[i + 1]] = [e[i + 1], e[i]];
    assert.notEqual(X.left(+e.join("") - n, 11), 0);
  }
}
for (let e = 1; e < 2000; e++) {
  const { nine, eleven } = X.noticed(5000, 5000 - e);
  eq(!nine && !eleven, e % 99 === 0);
}
for (const k of upto(6)) assert(X.noticed(1000, 1000 + 99 * 3 + [1, 10, 25, 40, 58, 70][k]).nine && X.noticed(1000, 1000 + [1, 10, 25, 40, 58, 70][k]).eleven);

// the coins
eq(X.heard(upto(16).map((i) => [3, 6, 9].includes(i))), 12);
{
  const count = Array(16).fill(0);
  for (let m = 0; m < 65536; m++) {
    const b = upto(16).map((i) => (m >> i) & 1), v = X.heard(b);
    count[v]++;
    if (m % 97 === 0) for (const s of upto(16)) (b[v ^ s] ^= 1), eq(X.heard(b), s), (b[v ^ s] ^= 1);
  }
  assert(count.every((c) => c === 4096));
}
for (let t = 1; t < 16; t++) eq(upto(16).filter((i) => i < (i ^ t)).length, 8);

// detours: with five faults at least ninety of a hundred are right, for each x
for (let k = 0; k < 200; k++) {
  const c = Math.floor(Math.random() * 100), faults = new Map();
  while (faults.size < 5) faults.set(Math.floor(Math.random() * 100), 1 + Math.floor(Math.random() * 99));
  const f = X.machine(100, c, faults);
  for (const x of upto(100)) {
    const votes = upto(100).map((r) => X.detour(f, x, r)), [v, n] = X.elected(votes);
    eq(v, (c * x) % 100), assert(n >= 90);
  }
}

// the votes may be even, and the one in front need not have more than half
eq(X.standing([4, 3]), { value: null, count: 1, total: 2, majority: false });
eq(X.standing([4, 4, 3, 2, 1]), { value: 4, count: 2, total: 5, majority: false });
eq(X.standing([4, 4, 3]), { value: 4, count: 2, total: 3, majority: true });
eq(X.nearest(X.ROUND), { d: 6, all: [0, 1, 2] });

// every map from nine hours to three: the law, and the example at the border
{
  let far = 0;
  for (let m = 0; m < 3 ** 9; m++) {
    const f = upto(9).map((i) => Math.floor(m / 3 ** i) % 3), e = X.failures(f) / 81, d = X.nearest(f).d / 9;
    if (e < 1 / 6) assert(d <= e / (1 - 2 * e) + 1e-12);
    if (e <= 18 / 81 + 1e-12 && d > 0.5) far++;
  }
  eq(X.ROUND, [0, 0, 1, 1, 1, 2, 2, 2, 0]), eq(X.failures(X.ROUND), 18);
  eq([0, 1, 2].map((c) => X.ROUND.filter((v, x) => v === (c * x) % 3).length), [3, 3, 3]);
  assert(far >= 1);
}
// the votes, for a group in which the order matters, with chance maps near a homomorphism
{
  const G = X.all(4), at = new Map(G.map((g, i) => [g.join(""), i])), T = G.map((a) => G.map((b) => at.get(X.after(a, b).join("")))), inv = G.map((g) => at.get(X.back(g).join("")));
  for (let k = 0; k < 60; k++) {
    const f = upto(24), n = k % 3;
    for (let i = 0; i < n; i++) f[Math.floor(Math.random() * 24)] = Math.floor(Math.random() * 24);
    let bad = 0;
    for (const x of upto(24)) for (const y of upto(24)) bad += T[f[x]][f[y]] !== f[T[x][y]];
    const e = bad / 576;
    if (e >= 1 / 6) continue;
    const phi = upto(24).map((x) => X.elected(upto(24).map((r) => T[f[T[x][r]]][inv[f[r]]])));
    assert(phi.every(([, c]) => c / 24 >= 1 - 2 * e - 1e-12));
    for (const x of upto(24)) for (const y of upto(24)) eq(T[phi[x][0]][phi[y][0]], phi[T[x][y]][0]);
    assert(phi.filter(([v], x) => v !== f[x]).length / 24 <= e / (1 - 2 * e) + 1e-12);
  }
}

// forgetting one move
for (const [n, sizes] of [[3, [3, 6]], [4, [4, 12, 24]], [5, [60, 120]]]) {
  const G = X.all(n), found = new Set(G.filter((p) => X.cycles(p).length).map((p) => X.products(X.looks(p, G), n).size));
  eq([...found].sort((a, b) => a - b), sizes);
}
eq(X.products(X.looks(X.round(6, [0, 1, 2]), X.all(6)), 6).size, 360);
{
  // the even moves of five cards have no kernel but the two
  const E = X.all(5).filter(X.even);
  for (const p of E) if (X.cycles(p).length) eq(X.products(X.looks(p, E), 5).size, 60);
}
{
  // four cards and the three ways to make two pairs of them
  const ways = [[0, 1, 2, 3], [0, 2, 1, 3], [0, 3, 1, 2]], name = ([a, b, c, d]) => [[a, b], [c, d]].map((q) => q.sort().join("")).sort().join("|");
  const names = ways.map(name), on = (g) => ways.map((w) => names.indexOf(name(w.map((i) => g[i])))).join("");
  const G = X.all(4);
  eq(new Set(G.map(on)).size, 6);
  eq(G.filter((g) => on(g) === "012").map((g) => X.cycles(g).length).sort(), [0, 2, 2, 2]);
  eq(on(X.swap(4, 0, 1)), "021"), eq(on(X.swap(4, 1, 2)), "102");
  eq(X.after(X.round(4, [0, 1, 2, 3]), X.after(X.swap(4, 0, 1), X.swap(4, 2, 3))), X.swap(4, 0, 2));
  // an exchange changes the number of pairs in the wrong order by an odd number
  for (const g of G) for (const i of upto(4)) for (const j of upto(i)) assert(X.even(g) !== X.even(X.after(X.swap(4, i, j), g)));
}
const r = (...c) => X.round(5, c.map((i) => i - 1)), swap = (a, b) => X.swap(5, a - 1, b - 1);
eq(X.commutator(r(1, 2, 3), r(1, 2, 4)), X.after(swap(1, 2), swap(3, 4)));
eq(X.commutator(r(1, 2, 3), r(1, 4, 2)), X.after(swap(1, 4), swap(2, 3)));
eq(X.cycles(X.commutator(swap(1, 2), swap(2, 3))).map((c) => c.length), [3]);
eq(X.after(swap(1, 2), swap(2, 3)), r(1, 2, 3)); // (a b)(b c) is the round (a b c)
eq(X.after(swap(1, 2), swap(3, 4)), X.after(r(1, 2, 3), r(2, 3, 4)));
eq(X.commutator(X.after(swap(1, 2), swap(3, 4)), r(1, 2, 5)), r(1, 2, 5));
eq(X.commutator(r(1, 2, 3, 4, 5), r(1, 2, 3)), r(1, 4, 2));
for (const n of [4, 5, 6]) for (const k of X.all(n).filter((p) => X.cycles(p).length)) {
  const a = k.findIndex((j, i) => j !== i), b = k[a], options = upto(n).filter((c) => ![a, b, k[b]].includes(c));
  assert(options.length);
  for (const c of options) {
    const m = X.commutator(k, X.round(n, [a, b, c]));
    assert(X.cycles(m).length && X.even(m) && m.filter((j, i) => j !== i).length <= 5);
  }
}

// the cups
{
  const rounds = X.all(5).filter((p) => X.cycles(p).length === 1 && X.cycles(p)[0].length === 3), seen = new Set();
  eq(rounds.length, 20);
  eq(X.commutator(r(1, 2, 3), r(3, 4, 5)), r(1, 4, 3));
  for (const a of rounds) for (const b of rounds) {
    const c = X.commutator(a, b), k = X.cycles(c), common = X.cycles(a)[0].filter((i) => X.cycles(b)[0].includes(i)).length;
    if (common === 1) assert(k.length === 1 && k[0].length === 3), seen.add(c.join(""));
    if (common === 2) assert(k.length === 2);
    if (common === 3) eq(k.length, 0);
    for (const x of [0, 1]) for (const y of [0, 1]) {
      const end = X.visits(a, b, x, y).reduce((w, m) => X.after(m, w), X.still(5));
      eq(end, x && y ? c : X.still(5));
    }
  }
  eq(seen.size, 20);
  // "and" for 2ᵏ switches, by the recipe of the text
  const list = (sigma, from, n) => {
    if (n === 1) return [[from, sigma]];
    for (const a of rounds) for (const b of rounds) if (X.commutator(a, b).join() === sigma.join()) {
      const P = list(a, from, n / 2), Q = list(b, from + n / 2, n / 2), undo = (W) => [...W].reverse().map(([s, m]) => [s, X.back(m)]);
      return [...P, ...Q, ...undo(P), ...undo(Q)]; // written as a product, the last one is done first
    }
  };
  for (const n of [1, 2, 4, 8]) {
    const L = list(r(1, 2, 3), 0, n);
    eq(L.length, n * n);
    for (let m = 0; m < 2 ** n; m++) eq(L.reduceRight((w, [s, move]) => ((m >> s) & 1 ? X.after(move, w) : w), X.still(5)), m === 2 ** n - 1 ? r(1, 2, 3) : X.still(5));
  }
  // commutators, again and again
  const steps = (n) => {
    const out = [];
    let G = X.all(n);
    while (G.length > 1 && out.length < 6) {
      const c = new Set(G.flatMap((a) => G.map((b) => X.commutator(a, b).join(""))));
      G = [...X.products([...c], n)].map((w) => [...w].map(Number));
      out.push(G.length);
    }
    return out;
  };
  eq(steps(3), [3, 1]), eq(steps(4), [12, 4, 1]), eq(steps(5).slice(0, 3), [60, 60, 60]);
}

// words without rules: every word with at most seven letters
{
  let words = [""];
  for (let n = 1; n <= 7; n++) {
    words = words.flatMap((w) => [..."abAB"].filter((l) => w[0] !== X.opposite(l)).map((l) => l + w));
    eq(words.length, 4 * 3 ** (n - 1));
    for (const w of words) {
      const [a, b] = ["a", "b"].map((k) => X.complete(X.demands(w, k), n + 1));
      eq([...a].sort((x, y) => x - y), upto(n + 1)), eq([...b].sort((x, y) => x - y), upto(n + 1));
      eq(X.run(w, a, b, 0), n);
    }
  }
  eq(X.inFront("ab", "A"), "b");
}
// four in a circle, among the moves of five things: only 1
{
  const G = X.all(5), key = new Map(G.map((g, i) => [g.join(""), i])), T = G.map((a) => G.map((b) => key.get(X.after(a, b).join("")))), inv = G.map((g) => key.get(X.back(g).join(""))), one = key.get("01234");
  const next = G.map((_, a) => upto(120).filter((b) => T[T[a][b]][inv[a]] === T[b][b]));
  let n = 0;
  for (const a of upto(120)) for (const b of next[a]) for (const c of next[b]) for (const d of next[c]) if (next[d].includes(a)) n++, eq([a, b, c, d], [one, one, one, one]);
  eq(n, 1);
}
eq([90 % 9, 90 % 10, 90 % 91], [0, 0, 90]);

// the closing problems
for (const p of [2, 3, 5]) for (let m = 1; m < p ** 4; m++) {
  const D = upto(4).map((i) => Math.floor(m / p ** i) % p);
  let blind = 0;
  for (const x of upto(p)) for (const y of upto(p)) blind += (D[0] * x + D[1] * y) % p === 0 && (D[2] * x + D[3] * y) % p === 0;
  assert(blind <= p);
}
for (const p of [3, 5, 7, 11, 13, 17]) {
  const sq = new Set(upto(p).slice(1).map((x) => (x * x) % p)), no = upto(p).slice(1).filter((x) => !sq.has(x));
  eq(sq.size, (p - 1) / 2);
  for (const u of no) for (const v of no) assert(sq.has((u * v) % p));
}
{
  const units = upto(15).filter((x) => gcd(x, 15) === 1);
  eq(units, [1, 2, 4, 7, 8, 11, 13, 14]), eq([...new Set(units.map((x) => (x * x) % 15))].sort(), [1, 4]);
  for (const [p, q] of [[3, 7], [5, 7], [11, 13]]) {
    const U = upto(p * q).filter((x) => x && gcd(x, p * q) === 1);
    eq(new Set(U.map((x) => (x * x) % (p * q))).size, U.length / 4);
  }
}
{
  const D4 = [...X.products(["1230", "3210"], 4)].map((w) => [...w].map(Number));
  eq([D4.length, D4.filter((x) => X.after(x, x).join("") === "0123").length], [8, 6]);
}
for (const p of [5, 7, 101]) for (let k = 0; k < 50; k++) {
  const [a, b, c] = upto(3).map(() => Math.floor(Math.random() * p)), P = (x) => X.left(a * x * x + b * x + c, p);
  for (const x of upto(p)) for (const s of [0, 1, 2, p - 1]) eq(P(x), X.left(3 * P(x + s) - 3 * P(x + 2 * s) + P(x + 3 * s), p));
}
