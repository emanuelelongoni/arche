// By numbers: what the pieces and the text say.
import assert from "node:assert/strict";
import fs from "node:fs";
import * as X from "./math.js";
const text = fs.readFileSync(new URL("./text.md", import.meta.url), "utf8");
const says = (s) => assert(text.includes(s), `the text no longer says: ${s}`);
const { range } = X;
let seed = 4711;
const any = (n) => ((seed = (seed * 48271) % 2147483647), seed % n);
const maps = function* (n, k = n) { const f = Array(n).fill(0); for (;;) { yield [...f]; let i = 0; while (i < n && ++f[i] === k) f[i++] = 0; if (i === n) return; } };

// ---- finite crowds ----
for (let n = 1; n <= 5; n++) for (const f of maps(n)) {
  const ring = range(n).filter((x) => X.ringOf(f, x));
  assert(ring.length > 0);
  assert.deepEqual(X.occupied(f, n - 1), ring);
  for (let k = 0; k < n; k++) if (X.occupied(f, k + 1).length === X.occupied(f, k).length) assert.deepEqual(X.occupied(f, k), ring);
  assert.equal(new Set(f).size === n, ring.length === n);
}
assert.equal(X.settles([0, 0, 1, 2, 3, 4, 5, 6, 7]), 8);

// ---- the book ----
for (const f of [...X.books, ...range(3000).map(() => range(1 + 2 + any(30)).map((_, i, a) => 1 + any(a.length - 1)))]) {
  const n = f.length - 1, { a, r, seen } = X.walk(f), { t, at } = X.meeting(f);
  assert(a >= 1 && t % r === 0 && t >= a && t <= a + r - 1 && t <= n);
  let s = 0, q = at, was;
  for (let i = 0; i < a; i++) assert.notEqual(s, q), (was = [s, q]), (s = f[s]), (q = f[q]);
  assert(s === q && s === seen[a] && was[0] !== was[1] && f[was[0]] === f[was[1]]);
  assert(3 * t + 2 * a <= 5 * n);
}
X.books.forEach((f) => assert(f.length === 13 && f.every((x) => x >= 1 && x <= 12)));
{
  const gcd = (a, b) => (b ? gcd(b, a % b) : a), f = (x) => (x * x + 1) % 6557;
  let s = 2, q = 2;
  const places = range(4).map(() => ((s = f(s)), (q = f(f(q))), [s, q, gcd(Math.abs(s - q), 6557)]));
  assert.deepEqual(places.map((p) => p[2]), [1, 1, 1, 79]);
  assert.deepEqual([places[0], places[3]], [[5, 26, 1], [5897, 1315, 79]]);
  assert.equal(79 * 83, 6557);
  says("The difference is $4582$");
  assert.equal(5897 - 1315, 4582);
}

// ---- houses ----
const perms = (l) => (l.length ? l.flatMap((x, i) => perms([...l.slice(0, i), ...l.slice(i + 1)]).map((p) => [x, ...p])) : [[]]);
const spoiled = (wish, p) => {
  const n = p.length, rank = (x, h) => wish[x].indexOf(h);
  return range(2 ** n).slice(1).some((m) => { const T = range(n).filter((x) => m >> x & 1); return perms(T).some((q) => T.every((x, i) => rank(x, q[i]) <= rank(x, p[x])) && T.some((x, i) => rank(x, q[i]) < rank(x, p[x]))); });
};
{
  const P = perms(range(4));
  for (let i = 0; i < 150; i++) {
    const wish = range(4).map(() => P[any(24)]), good = P.filter((p) => !spoiled(wish, p)), got = X.trade(wish).gets;
    assert.deepEqual(good, [got]);
    for (const other of P) assert(wish[1].indexOf(X.trade(wish.map((w, x) => (x === 1 ? other : w))).gets[1]) >= wish[1].indexOf(got[1]));
  }
  const t = X.trade(X.wishes);
  assert(X.wishes.every((w) => [...w].sort().join() === "0,1,2,3,4,5"));
  assert.deepEqual(t.order.map((r) => r.length), [3, 2, 1]);
  assert.equal(t.gets[1], 4);
  for (const h of range(6)) { const g = X.trade(X.lie(h)).gets[1]; assert(X.wishes[1].indexOf(g) >= 2); }
  assert(range(6).some((h) => X.trade(X.lie(h)).gets[1] !== 4));
}

// ---- half steps ----
const halves = (f) => [...maps(f.length)].filter((g) => X.isHalf(f, g));
for (const [l, yes] of [[[1], 1], [[2], 0], [[3], 1], [[4], 0], [[5], 1], [[6], 0], [[2, 2], 1], [[2, 1], 0], [[1, 1], 1], [[3, 3], 1], [[2, 2, 2], 0], [[2, 4], 0]]) assert.equal(halves(X.crowdOf(l)).length > 0, !!yes, l.join());
{ // the piece: what follows from the first steps finds all half steps of two rings of four
  const f = X.crowdOf([4, 4]);
  const good = range(8).filter((y) => { const r = X.follow(f, [], 0, y); return r.ok && X.isHalf(f, r.g); });
  assert.deepEqual(good, [4, 5, 6, 7]);
  assert(range(4).every((y) => !X.follow(X.crowdOf([4]), [], 0, y).ok));
  assert.deepEqual(range(5).filter((y) => X.follow(X.crowdOf([5]), [], 0, y).ok), [3]);
  const t = X.crowdOf([3, 5]), one = X.follow(t, [], 0, 2), two = X.follow(t, one.g, 3, 6);
  assert(one.ok && two.ok && X.isHalf(t, two.g));
}
{
  const f = (x) => x * x - 2, a = (Math.sqrt(5) - 1) / 2, b = (-1 - Math.sqrt(5)) / 2, near = (x, y) => assert(Math.abs(x - y) < 1e-9);
  near(f(a), b), near(f(b), a);
  for (const x of [-3, -0.3, 1.7]) {
    near(f(f(x)) - x, (x * x - x - 2) * (x * x + x - 1));
    for (const c of [-3, 0.5]) near((x * x + c) ** 2 + c - x, (x * x - x + c) * (x * x + x + c + 1));
    near(Math.abs(Math.abs(x) ** Math.SQRT2) ** Math.SQRT2, x * x);
  }
}
assert.equal(2027 % 2, 1);

// ---- hats ----
const least = (f) => [1, 2, 3, 4].find((k) => [...maps(f.length, k)].some((c) => !X.clashes(f, c).length));
for (let n = 2; n <= 5; n++) for (const f of maps(n)) {
  if (f.some((y, x) => x === y)) continue;
  assert.equal(X.clashes(f, X.dress(f)).length, 0);
  const even = X.rings(f).every((r) => r.length % 2 === 0);
  assert.equal(least(f), even ? 2 : 3);
}
X.hatCrowds.forEach((f) => assert(f.length === 10 && f.every((y, x) => y !== x) && !X.clashes(f, X.dress(f)).length));
assert.deepEqual(X.hatCrowds.map((f) => X.rings(f).every((r) => r.length % 2 === 0)), [false, false, false, true]);
for (let k = 1; k < 9; k++) for (let d = 1; d <= 2 * k; d++) assert(d <= k || 2 * k + 1 - d <= k);

// ---- orders ----
for (const p of Object.values(X.pictures)) {
  assert(X.isPicture(p));
  assert.deepEqual(X.differs(X.orders.two[1], p), []);
  assert.deepEqual(X.differs(X.orders.stay[1], p), []);
}
for (const o of ["back", "alone"]) assert(Object.values(X.pictures).some((p) => X.differs(X.orders[o][1], p).length));

// ---- problems, and the numbers at the end ----
assert.equal([...maps(4)].filter((f) => f.every((y) => f[y] === y)).length, 41);
for (const f of maps(4)) for (const g of maps(4)) if (f.every((_, x) => f[g[x]] === g[f[x]])) X.inRings(f).forEach((x) => assert(X.inRings(f).includes(g[x])));
const sum = (n) => range(n).slice(1).filter((d) => n % d === 0).reduce((a, b) => a + b, 0);
assert.deepEqual([12, 16, 15, 9, 4, 3, 6, 220, 284].map(sum), [16, 15, 9, 4, 3, 1, 6, 284, 220]);
