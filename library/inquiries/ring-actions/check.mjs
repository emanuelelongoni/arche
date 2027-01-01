// By numbers: what the pieces and the text say.
import assert from "node:assert/strict";
import * as X from "./math.js";
const same = assert.deepEqual, mod = (a, n) => ((a % n) + n) % n;

// the tables: ours is fair; of the three ways for five only one is
for (const n of X.PARTIES) { const t = X.tally(n, X.ours(n)); same([t.once, t.twice], [t.pairs, t.pairs]); }
same([[1, 4, 2, 3], [1, 2, 3, 4], [1, 3, 2, 4]].map((s) => X.tally(5, s).once), [10, 0, 0]);
// tables from a quarter turn on other clocks, and on the square over five hours
for (const [n, m] of [[17, 4], [25, 7], [29, 12], [65, 8], [65, 18], [85, 13]]) {
  assert.equal(mod(m * m + 1, n), 0);
  const seen = new Set([0]), w = Array(n).fill(0), a = Array(n).fill(0);
  for (let x = 1; x < n; x++) if (!seen.has(x)) {
    const c = [x, x * m, -x, -x * m].map((v) => mod(v, n));
    assert.equal(new Set(c).size, 4);
    c.forEach((v) => seen.add(v));
    for (const [p, q] of [[0, 2], [1, 3]]) w[mod(c[p] - c[q], n)]++, w[mod(c[q] - c[p], n)]++;
    for (const [p, q] of [[0, 1], [1, 2], [2, 3], [3, 0]]) a[mod(c[p] - c[q], n)]++, a[mod(c[q] - c[p], n)]++;
  }
  assert(w.slice(1).every((v) => v === 1) && a.slice(1).every((v) => v === 2));
}

// which clocks have a quarter turn, and how many
same([7, 10, 17, 21, 25, 65, 1105].map((n) => X.roots(n).length), [0, 2, 2, 0, 2, 4, 8]);
same(X.roots(65), [8, 18, 47, 57]), same(X.roots(5), [2, 3]), same(X.roots(13), [5, 8]), same(X.roots(17), [4, 13]);
assert.equal((8 * 18) % 65, 14), assert.equal((14 * 14) % 65, 1), same([14 % 5, 14 % 13], [4, 1]);
// quarter turns on pairs of hours modulo p: six for 3; and the sizes of the law against all groups Z/a x Z/ab up to 60
const turnsOf = (a, b) => { // additive maps of Z/a x Z/b, by the images of the two generators
  let k = 0;
  for (let p = 0; p < a; p++) for (let q = 0; q < b; q++) { if (mod(a * q, b)) continue; for (let r = 0; r < a; r++) { if (mod(b * r, a)) continue; for (let s = 0; s < b; s++) if (!mod(p * p + q * r + 1, a) && !mod(p * q + q * s, b) && !mod(r * p + s * r, a) && !mod(r * q + s * s + 1, b)) k++; } }
  return k;
};
assert.equal(turnsOf(3, 3), 6);
const allowed = (n) => { for (let p = 2; n > 1; p++) { let k = 0; while (n % p === 0) n /= p, k++; if (p % 4 === 3 && k % 2) return false; } return true; };
for (let n = 1; n <= 50; n++) { let any = false; for (let a = 1; a * a <= n; a++) if (n % (a * a) === 0 && turnsOf(a, n / a) > 0) any = true; assert.equal(any, allowed(n), `size ${n}`); }

// grids
const fit = (g, p, q) => X.image(g, p, q).every((v) => Math.abs(v - Math.round(v)) < 1e-9);
for (const g of X.GRIDS) for (let p = -6; p <= 6; p++) for (let q = -6; q <= 6; q++) { assert.equal(fit(g, p, q), X.fits(g, p, q)); if ((p || q) && fit(g, p, q)) { const z = X.dot(g, p, q); assert(Math.abs(z[0] ** 2 + z[1] ** 2 - X.share(g, p, q)) < 1e-9); } }
for (const g of X.GRIDS) if (g[2]) { const [a, b, c] = g[2], t = g[1], s = X.C.mul(t, t); assert(Math.hypot(a * s[0] + b * t[0] + c, a * s[1] + b * t[1]) < 1e-12); }
// 3 + 4i: m lies in zL only for multiples of 25
for (let m = 1; m < 25; m++) assert(m * 3 % 25 || m * 4 % 25);

// two buttons: closure against the law, for all pairs of matrices modulo 2 and for all modulo 3 with a fixed partner
const all = (n) => Array.from({ length: n ** 4 }, (_, i) => [i % n, Math.floor(i / n) % n, Math.floor(i / n ** 2) % n, Math.floor(i / n ** 3)]);
const law = (gens, n) => {
  const A = X.closure(gens, n);
  if (X.kept(gens, n).length) return;
  if (A.length === n ** 4) return;
  assert.equal(A.length, n * n);
  for (const a of A) for (const b of A) same(X.mm(a, b, n), X.mm(b, a, n));
  assert(A.filter((m) => mod(m[0] * m[3] - m[1] * m[2], n) === 0).length === 1);
  assert.equal(new Set(A.map((m) => `${m[0]},${m[2]}`)).size, n * n);
};
for (const a of all(2)) for (const b of all(2)) law([a, b], 2);
for (const a of all(3)) for (const [, b] of X.BUTTONS) law([a, b], 3);
const B = Object.fromEntries(X.BUTTONS);
assert.equal(X.closure([B["Quarter turn"], B.Mirror]).length, 81), assert.equal(X.closure([B["Quarter turn"]]).length, 9), same(X.kept([B.Mirror, B.Shear]), [[1, 0]]);
{ const T = [0, 4, 1, 0]; same(X.kept([T], 5), [[1, 2], [1, 3]]); assert.equal(X.closure([T], 5).length, 25); }

// the words: count modulo two is the same after tearing, and for rs and sr
{
  const words = [""]; for (let i = 0; words.length < 40; i++) for (const c of "012") words.push(words[i] + c);
  const times = ([u, v], [w, y]) => (w.startsWith(v) ? [u + w.slice(v.length), y] : v.startsWith(w) ? [u, y + v.slice(w.length)] : null), t = (r) => (r && r[0] === r[1] ? 1 : 0);
  const few = words.slice(0, 13);
  for (const u of few) for (const v of few) for (const w of few) for (const y of few) assert.equal(t(times([u, v], [w, y])), t(times([w, y], [u, v])));
  // the product against the work on a word
  const act = ([u, v], z) => (z !== null && z.startsWith(v) ? u + z.slice(v.length) : null), z = "0121002012210";
  for (const u of few) for (const v of few) for (const w of few) for (const y of few) { const p = times([u, v], [w, y]); for (const h of few) assert.equal(act([u, v], act([w, y], h + z)), p ? act(p, h + z) : null); }
}

// knots
X.KNOTS.forEach(([, f], i) => {
  const tr = X.trace(f), pl = X.plan(tr);
  assert.equal(tr.k, [3, 5, 7, 4][i]);
  const cs = X.closing(i);
  assert.equal(cs.length, [2, 4, 6, 2][i]);
  for (const t of cs) assert(X.colours(pl, t).gap < 1e-9);
  // no other factor closes: the gap of a grid of factors is small only near these
  for (let a = -3; a <= 3; a += 0.137) for (let b = -3; b <= 3; b += 0.137) if (Math.hypot(a, b) > 0.2 && X.colours(pl, [a, b]).gap < 0.02) assert(cs.some((t) => Math.hypot(t[0] - a, t[1] - b) < 0.15));
  const named = tr.crossings.map((x) => [pl.name.get(x.from), pl.name.get(x.over), pl.name.get(x.to), x.sign]);
  const has = (...c) => assert(named.some((n) => String(n) === String(c)), `${i}: ${named.join(" ")}`);
  if (i === 0) has(0, 1, 2, 1), has(1, 2, 0, 1), has(2, 0, 1, 1);
  if (i === 3) has(0, 1, 2, 1), has(2, 0, 3, -1), has(3, 2, 1, 1), has(1, 3, 0, -1);
  if (i < 3) { // regular polygon or star: all distances from the middle are equal
    for (const t of cs) { const at = X.colours(pl, t).at, mid = at.reduce((s, v) => X.C.add(s, v), [0, 0]).map((v) => v / at.length), r = at.map((v) => Math.hypot(v[0] - mid[0], v[1] - mid[1])); assert(r.every((v) => Math.abs(v - r[0]) < 1e-9)); assert.equal(new Set(at.map((v) => v.map((w) => w.toFixed(6)).join())).size, tr.k); }
  }
});
{ const g = (1 + Math.sqrt(5)) / 2; assert(Math.abs(g * g - X.closing(3)[0][0]) < 1e-12 && Math.abs(1 / (g * g) - X.closing(3)[1][0]) < 1e-12); }
same([2, 3, 5, 7].map((p) => Array.from({ length: p - 1 }, (_, i) => i + 1).filter((t) => (t * t - t + 1) % p === 0)), [[], [2], [], [3, 5]]);

// tables of three
const triples = (n, starts) => { const c = Array(n).fill(0); for (const s of starts) for (const x of s) for (const y of s) if (x !== y) c[mod(x - y, n)]++; return c.slice(1).every((v) => v === 1); };
assert(triples(13, [[1, 3, 9], [2, 6, 5]]) && triples(7, [[1, 2, 4]]));
{
  const g = ([a, b]) => [mod(-b, 5), mod(a - b, 5)], neg = (v) => v.map((x) => mod(-x, 5)), seen = new Set(["0,0"]), count = {};
  let k = 0;
  for (let a = 0; a < 5; a++) for (let b = 0; b < 5; b++) if (!seen.has(`${a},${b}`)) {
    const x = [a, b], y = g(x), z = g(y), six = [x, y, z, neg(x), neg(y), neg(z)];
    assert.equal(new Set(six.map(String)).size, 6);
    six.forEach((v) => seen.add(String(v))), k++;
    for (const p of [x, y, z]) for (const q of [x, y, z]) if (p !== q) { const d = String([mod(p[0] - q[0], 5), mod(p[1] - q[1], 5)]); count[d] = (count[d] ?? 0) + 1; }
  }
  assert.equal(k, 4), assert.equal(Object.keys(count).length, 24), assert(Object.values(count).every((v) => v === 1));
}
// every line that a piece can say
for (const n of X.PARTIES) for (let k = 0; k < n; k++) assert(X.seatsSay(n, X.ours(n).slice(0, k), 0));
for (let n = 2; n < 42; n++) for (let m = 0; m < n; m++) assert.equal(X.turnsSay(n, m).includes("quarter turn"), X.roots(n).includes(m));
console.log("all right");
