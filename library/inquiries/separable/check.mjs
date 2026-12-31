// Tests by numbers of what the text and the pieces of "No slope" say.
import assert from "node:assert/strict";
import * as X from "./math.js";
const range = (n) => Array.from({ length: n }, (_, i) => i), same = (a, b, m) => assert.deepEqual(a, b, m);
const random = (n, p) => range(n).map(() => Math.floor(Math.random() * p));
const empty = (f) => f.every((c) => c === 0);
const all = (n, p) => range(p ** n).map((c) => [...range(n).map((i) => Math.floor(c / p ** i) % p), 1]);

// thirteen boxes: five moves are enough and four are not; which ones come back
for (const p of [2, 3, 5, 7]) {
  for (const i of range(13)) {
    let f = range(13).map((j) => +(i === j)), g = f;
    for (const _ of range(p)) f = X.move(f, p);
    for (const _ of range(p - 1)) g = X.move(g, p);
    assert(empty(f)), assert.equal(empty(g), i % p !== p - 1);
  }
}
// one in q has a multiple root, from degree 2 on
for (const [p, n] of [[2, 2], [2, 3], [2, 6], [3, 2], [3, 4], [5, 2], [5, 3], [7, 3]]) assert.equal(all(n, p).filter((f) => X.twice(f, p)).length, p ** (n - 1));
// the curve with the tip
for (const p of [5, 7, 11, 13]) {
  let n = 0;
  for (const b of range(p)) for (const c of range(p)) { const t = X.twice([c, b, 0, 1], p); assert.equal(t, X.tip(b, c, p) !== undefined); n += t; }
  assert.equal(n, p);
}
// cubes and squares
same(X.near(2, 3, 0), [0, 0, 3, 0, 8]);
for (const a of range(13).map((i) => i - 6)) for (const b of range(25).map((i) => (i - 12) / 1)) for (const c of range(7).map((i) => i - 3)) { const d = X.near(a, b, c); if (d.some((x) => x)) assert(d.findIndex((x) => x) <= 2); }
// polynomials with the sum zero: the bound, tried modulo 5 and 7
for (const p of [5, 7]) for (const _ of range(300)) {
  const a = X.trim(random(5, p)), b = X.trim(random(5, p));
  if (!a.length || !b.length) continue;
  const c = X.add(a, b, p);
  if (!c.length || X.common(a, b, p).length > 1) continue;
  if (![a, b, c].some((f) => X.slope(f, p).length)) continue;
  // different roots in a large field: the degree minus that of the common factors, taken floor by floor
  const roots = (f) => { const s = X.slope(f, p); if (f.length < 2) return 0; if (!s.length) return roots(f.filter((_, i) => i % p === 0)); let g = X.common(f, s, p), h = f; const quotient = (u, v) => { let r = u, q = []; const k = X.inverse(v.at(-1), p); while (r.length >= v.length) { const e = (r.at(-1) * k) % p, d = r.length - v.length; q[d] = e; r = X.trim(r.map((x, i) => (i >= d ? X.mod(x - e * v[i - d], p) : x))); } return Array.from(q, (x) => x ?? 0); };
    // simple part times what is left: degrees below p, so one step is enough unless a p-th power remains
    const once = quotient(h, g); let left = g; for (let c; (c = X.common(left, once, p)).length > 1; ) left = quotient(left, c); return once.length - 1 + (left.length > 1 ? roots(left) : 0); };
  const N = roots(a) + roots(b) + roots(c);
  assert(Math.max(a.length, b.length, c.length) - 1 <= N - 1, `${a} | ${b}`);
}
// tangents meet the curve at least twice, counted with multiplicity, and the three roots add up to s²
for (const p of [7, 11, 13]) for (const a of range(p)) for (const b of range(p)) for (const [x, y] of X.points(a, b, p)) {
  const s = X.tangent(a, [x, y], p);
  if (s === undefined) { assert.equal(y, 0); continue; }
  const l = [X.mod(y - s * x, p), s], g = X.add([b, a, 0, 1], X.mul(X.trim(l), X.trim(l), p), p, 1, -1);
  assert.equal(X.at(g, x, p), 0), assert.equal(X.at(X.slope(g, p), x, p), 0);
  const third = X.mod(s * s - 2 * x, p);
  assert.equal(X.at(g, third, p), 0);
  assert(X.along([x, y], s, p).filter(([u, v]) => X.points(a, b, p).some(([c, d]) => c === u && d === v)).length <= 2);
}
// places
same(X.split(12, 2), { d: 2, m: 3, e: 4 }), same(X.split(6, 3), { d: 1, m: 2, e: 3 });
// the test: against a search for polynomial solutions u' under = top u
for (const e of X.equations) for (const p of [3, 5, 7]) {
  const size = p * 2, basis = range(size).map((i) => { const u = range(i + 1).map((j) => +(j === i)), h = X.trim(e.under.map((c) => X.mod(c, p))), t = X.trim(e.top.map((c) => X.mod(c, p))); return X.add(X.mul(X.slope(u, p), h, p), X.mul(t, u, p), p, 1, -1); });
  // rank by elimination
  let rows = basis.map((r) => range(size + 3).map((i) => r[i] ?? 0)), rank = 0;
  for (const c of range(size + 3)) { const k = rows.findIndex((r, i) => i >= rank && r[c]); if (k < 0) continue; [rows[rank], rows[k]] = [rows[k], rows[rank]]; const v = X.inverse(rows[rank][c], p); rows = rows.map((r, i) => (i > rank && r[c] ? r.map((x, j) => X.mod(x - r[c] * v * rows[rank][j], p)) : r)); rank++; }
  assert.equal(rank < size, X.solvable(e, p), `${e.name} modulo ${p}`);
}
const says = (i) => X.primes.filter((p) => X.solvable(X.equations[i], p));
same(says(0), X.primes), same(says(1), X.primes), same(says(2), []), same(says(3), []);
same(says(4), X.primes.filter((p) => p % 4 === 1));
same(says(5), X.primes.filter((p) => [1, 7].includes(p % 8)));
// eyes
for (const p of [2, 3, 5]) X.pascal(40, p).forEach((r, n) => r.forEach((c, k) => { const a = X.digits(n, p), b = X.digits(k, p); assert.equal(c !== 0, b.every((x, i) => x <= (a[i] ?? 0))); }));
// weights from slopes
{
  const r = [1, 2, 4, 7], w = r.map((x) => 1 / r.filter((y) => y !== x).reduce((s, y) => s * (x - y), 1));
  range(4).forEach((k) => assert(Math.abs(r.reduce((s, x, i) => s + x ** k * w[i], 0) - +(k === 3)) < 1e-9));
}
for (const p of [3, 5, 7]) { const f = range(p + 1).map((i) => (i === p ? 1 : i === 1 ? p - 1 : 0)); same(X.slope(f, p), [p - 1]), assert(range(p).every((x) => X.at(f, x, p) === 0)); }
// the coordinates of 1/(1 + x) for p = 3, and cubes near squares where p ones are 0
same(X.mul([1, 1], X.mul([1, 1], [1, 1], 3), 3), [1, 0, 0, 1]), same(X.mul([1, 1], [1, 1], 3), [1, 2, 1]);
// a step with square 0 leaves the p-th power alone
for (const p of [2, 3, 5]) for (const w of range(p)) { let u = [1, 0]; for (const _ of range(p)) u = [u[0] * 2, u[0] * w + u[1] * 2]; same([u[0] % p, u[1] % p], [2 ** p % p, 0]); }
