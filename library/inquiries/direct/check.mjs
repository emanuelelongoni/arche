// By numbers: what the pieces and the text say.
import assert from "node:assert/strict";
import * as X from "./math.js";
const size = (b) => X.reach(b).length, pick = (b, i) => b.map((x) => [x[i]]);

// two plates
for (const [k, n] of Object.entries({ first: 3600, second: 60, third: 3600 })) {
  const b = X.wirings[k];
  assert.equal(size(b), n), assert.equal(size(pick(b, 0)), 60), assert.equal(size(pick(b, 1)), 60);
}
{
  const [x, y] = X.wirings.first;
  assert.deepEqual(x.map(X.order), [3, 5]), assert.deepEqual(y.map(X.order), [5, 3]);
  const [u, v] = X.wirings.third, w = [0, 1].map((i) => X.chain(u[i], X.back(v[i])));
  assert.deepEqual(w.map(X.order), [3, 2]), assert.deepEqual(u.map(X.order), [3, 3]), assert.deepEqual(v.map(X.order), [5, 5]);
  const [p, q] = X.wirings.second, name = X.ring(5, 2, 1, 3); // the slots 2, 3, 1 get the names 1, 2, 3
  for (const b of [p, q]) assert.deepEqual(X.chain(X.chain(X.back(name), b[1]), name), b[0]);
}
// four discs: 576, 96 and 24, and with two buttons never 288
assert.deepEqual(["a", "b", "c"].map((k) => size(X.four[k])), [576, 96, 24]);
for (const k of "abc") {
  const H = X.reach(X.four[k]), [rows, columns] = X.sorted(H), has = new Set(H.map(String)), b = { a: 24, b: 4, c: 1 }[k];
  assert.equal(new Set(columns.map(String)).size, 24);
  rows.forEach((r, i) => columns.forEach((c, j) => assert.equal(has.has(String([r, c])), Math.floor(i / b) === Math.floor(j / b))));
}
{
  const all = X.orders(4), good = all.flatMap((x) => all.filter((y) => size([[x], [y]]) === 24).map((y) => [x, y])), sizes = new Set();
  const [x, y] = good[0], [u, v] = good.find(([p]) => X.even(p) !== X.even(x));
  for (const [s, t] of [[x, y], [u, v]]) for (const [p, q] of good) sizes.add(size([[s, p], [t, q]]));
  assert.deepEqual([...sizes].sort((a, b) => a - b), [24, 96, 576]);
  for (const p of all) {
    assert.equal(X.even(p), X.even(X.splits(p)));
    for (const q of all) assert.deepEqual(X.splits(X.chain(p, q)), X.chain(X.splits(p), X.splits(q)));
  }
  const three = [[X.ring(4, 1, 2, 3, 4), X.ring(4, 1, 2, 3, 4)], [X.ring(4, 1, 2), X.ring(4, 1, 2)], [X.ring(4, 1, 2, 3), X.one(4)]];
  assert.equal(size(three), 288);
}
// independent questions
for (let n = 2; n < 40; n++) {
  let found = false;
  for (let a = 1; a < n; a++) for (let b = 1; b < n; b++) if ((a * b) % n === 0 && (a * b) / n <= Math.min(a, b) && a + b - (a * b) / n <= n) found = true;
  const prime = Array.from({ length: n - 2 }, (_, i) => i + 2).every((d) => n % d);
  assert.equal(found, !prime);
}
for (const n of [2, 3, 4, 5]) {
  const all = X.orders(n);
  for (let top = 0; top < n; top++) assert.equal(all.filter((p) => p[0] === top && X.even(p)).length * 2 === all.length / n, n > 2);
}
// three plates
{
  const { U, V } = X.spare, c = [0, 1, 2].map((i) => X.chain(X.chain(U[i], V[i]), X.chain(X.back(U[i]), X.back(V[i]))));
  assert(X.rests(U[0]) && !X.rests(U[1]) && !X.rests(U[2]) && X.rests(V[1]) && !X.rests(V[0]) && !X.rests(V[2]));
  assert(X.rests(c[0]) && X.rests(c[1]) && !X.rests(c[2]));
}
// the sign: 24 by turns, 48 with the centre
{
  const start = [[1, 0, 0], [0, 1, 0], [0, 0, 1]], close = (f) => {
    const seen = new Map([[String(start), start]]), list = [start];
    for (const s of list) for (const g of f) { const t = s.map(g); if (!seen.has(String(t))) seen.set(String(t), t), list.push(t); }
    return list;
  }, turns = [0, 1, 2].map(X.quarter);
  assert.equal(close(turns).length, 24), assert(close(turns).every((s) => X.hand(s) === 1)), assert.equal(close([...turns, X.through]).length, 48);
}
// polygons: a product exactly for n = 2m with odd m. Look for two normal subgroups by brute force over the turns and mirrors [k, mirror]
for (let n = 3; n <= 12; n++) {
  const all = [0, 1].flatMap((m) => X.one(n).map((k) => [k, m])), mul = ([a, s], [b, t]) => [(((a + (s ? -b : b)) % n) + n) % n, s ^ t], key = ([k, m]) => k + n * m;
  const close = (g) => { const seen = new Map(g.map((x) => [key(x), x])); for (let go = true; go; ) { go = false; for (const x of [...seen.values()]) for (const y of [...seen.values()]) { const z = mul(x, y); if (!seen.has(key(z))) seen.set(key(z), z), (go = true); } } return seen; };
  const normal = (H) => [...H.values()].every((h) => all.every((g) => { const inv = g[1] ? g : [(n - g[0]) % n, 0]; return H.has(key(mul(mul(g, h), inv))); }));
  const subs = new Map();
  for (const x of all) for (const y of all) { const H = close([[0, 0], x, y]); if (normal(H)) subs.set([...H.keys()].sort((a, b) => a - b).join(), H); }
  const list = [...subs.values()].filter((H) => H.size > 1 && H.size < 2 * n);
  const product = list.some((A) => list.some((B) => A.size * B.size === 2 * n && [...A.keys()].filter((k) => B.has(k)).length === 1));
  assert.equal(product, n % 4 === 2, `polygon ${n}`);
}
// quaternions: the knobs, and that (a, b) turns two planes by the sum and the difference
{
  const mul = ([a, b, c, d], [e, f, g, h]) => [a * e - b * f - c * g - d * h, a * f + b * e + c * h - d * g, a * g - b * h + c * e + d * f, a * h + b * g - c * f + d * e], r = X.dice(3);
  for (let k = 0; k < 50; k++) {
    const A = 6 * r(), B = 6 * r(), x = [r(), r(), r(), r()], y = mul(mul([Math.cos(A), Math.sin(A), 0, 0], x), [Math.cos(B), Math.sin(B), 0, 0]);
    const turn = ([p, q], t) => [p * Math.cos(t) - q * Math.sin(t), p * Math.sin(t) + q * Math.cos(t)];
    [...turn([x[0], x[1]], A + B), ...turn([x[2], x[3]], A - B)].forEach((z, i) => assert(Math.abs(z - y[i]) < 1e-9));
  }
}
// rims
assert.equal(X.rims([..."aabb"]).count, 3), assert.equal(X.rims([..."abba"]).count, 3), assert.equal(X.rims([..."abab"]).count, 1);
for (let k = 1; k <= 4; k++) {
  const got = new Set(), put = (rest, feet, next) => {
    if (!feet.includes("")) return got.add(X.rims(feet).count);
    const i = feet.indexOf("");
    feet.forEach((f, j) => j > i && f === "" && put(rest, feet.map((g, l) => (l === i || l === j ? "abcd"[next] : g)), next + 1));
  };
  put(0, Array(2 * k).fill(""), 0);
  assert.deepEqual([...got].sort((a, b) => b - a), Array.from({ length: Math.floor(k / 2) + 1 }, (_, p) => k + 1 - 2 * p));
}
// lamps: p + 1 questions, free two by two
for (const p of [2, 3, 5, 7]) {
  const f = [...X.one(p).map((c) => (x, y) => (y + c * x) % p), (x) => x];
  for (const g of f) for (const h of f) if (g !== h) assert.equal(new Set(X.one(p * p).map((n) => `${g(n % p, Math.floor(n / p))},${h(n % p, Math.floor(n / p))}`)).size, p * p);
}
