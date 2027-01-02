// By numbers: what the pieces and the text say.
import assert from "node:assert/strict";
import * as X from "./math.js";
const { range, sum, parts } = X;
const eq = assert.deepEqual;

// ---- joining and breaking ----
const joined = (a, chance = Math.random) => { for (;;) { const p = range(a.length).flatMap((i) => range(i).filter((j) => a[i] === a[j]).map((j) => [i, j])); if (!p.length) return a; a = X.join(a, ...p[Math.floor(chance() * p.length)]); } };
const broken = (a) => { for (;;) { const i = a.findIndex((m) => m % 2 === 0); if (i < 0) return a; a = X.halve(a, i); } };
for (let n = 1; n < 21; n++) {
  const odd = parts(n).filter((a) => a.every((m) => m % 2)), dif = parts(n).filter(X.different), ends = odd.map((a) => joined(a));
  assert.equal(odd.length, dif.length);
  eq(new Set(ends.map(String)), new Set(dif.map(String)));
  odd.forEach((a, i) => { eq(joined(a), ends[i]); eq(broken(ends[i]), a); });
  const c = (f) => parts(n).filter(f).length;
  assert.equal(c((a) => a.every((m) => m % 10)), c((a) => a.every((m) => a.filter((x) => x === m).length < 10)));
}
eq(joined([3, 3, 3, 3, 3, 1, 1]), [12, 3, 2]);
const dif = [1n, ...Array(100).fill(0n)], all = [1n, ...Array(100).fill(0n)];
for (let m = 1; m < 101; m++) { for (let n = 100; n >= m; n--) dif[n] += dif[n - m]; for (let n = m; n < 101; n++) all[n] += all[n - m]; }
assert(dif[10] === 10n && dif[11] === 12n && dif[100] === 444793n && all[100] === 190569292n);
eq(all.slice(0, 11).map(Number), [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42]);

// ---- the same taken away ----
for (let t = 0; t < 2000; t++) { const f = X.shuffle(9), e = range(5).map((x) => X.walk(f, 5, 5, x).at(-1)[1]); assert(new Set(e).size === 5 && e.every((b) => b < 5)); }
eq([parts(9).filter((a) => a.every((m) => [1, 4].includes(m % 5))).length, parts(9).filter((a) => a.every((m, i) => !i || a[i - 1] - m > 1)).length], [5, 5]);

// ---- signs ----
const ordered = (n) => (n ? range(n).flatMap((i) => ordered(n - i - 1).map((a) => [i + 1, ...a])) : [[]]);
for (let n = 2; n < 11; n++) assert.equal(sum(ordered(n).map((a) => (-1) ** a.length)), 0);

// ---- the staircase ----
const special = new Map(range(9).flatMap((k) => [[(k * (3 * k - 1)) / 2, k], [(k * (3 * k + 1)) / 2, k]]));
for (let n = 1; n < 41; n++) {
  const list = parts(n).filter(X.different), alone = list.filter((a) => !X.lay(a) && !X.take(a));
  for (const a of list) {
    const u = X.lay(a), d = X.take(a), b = u ?? d;
    assert(!(u && d));
    if (b) assert(X.different(b) && sum(b) === n && Math.abs(b.length - a.length) === 1), eq((u ? X.take : X.lay)(b), a);
  }
  assert.equal(alone.length, special.has(n) ? 1 : 0);
  if (alone.length) assert.equal(alone[0].length, special.get(n));
  assert.equal(sum(list.map((a) => (-1) ** a.length)), special.has(n) ? (-1) ** special.get(n) : 0);
}
eq([7, 8, 9, 10, 11, 12].map((n) => [0, 1].map((e) => parts(n).filter((a) => X.different(a) && a.length % 2 === e).length)), [[3, 2], [3, 3], [4, 4], [5, 5], [6, 6], [7, 8]]);
for (let n = 1; n < 101; n++) assert.equal([...special].reduce((s, [m, k]) => s + (m <= n ? BigInt((-1) ** k) * all[n - m] : 0n), 0n), 0n);
assert.equal([...special].filter(([m]) => m > 0 && m <= 100).length, 16);
for (let n = 1; n < 9; n++) { // the smallest number moves
  const P = range(n + 1).flatMap((m) => parts(m).filter(X.different).flatMap((mu) => parts(n - m).map((la) => [mu, la])));
  const move = ([mu, la]) => { const t = Math.min(...mu, ...la); return mu.includes(t) ? [mu.filter((x) => x !== t), X.down([...la, t])] : [X.down([...mu, t]), la.filter((_, i) => i !== la.indexOf(t))]; };
  for (const p of P) { const q = move(p); assert(X.different(q[0]) && Math.abs(q[0].length - p[0].length) === 1); eq(move(q), p); }
}

// ---- words ----
const choose = (n, k) => (k < 0 || k > n ? 0 : k ? (choose(n - 1, k - 1) * n) / k : 1), W = (n, k, x) => X.coefficients(n, k).reduce((s, m, d) => s + m * x ** d, 0);
eq(X.coefficients(4, 2), [1, 1, 2, 1, 1]);
for (const n of range(10)) for (const k of range(n + 1)) {
  const w = X.words(n, k), v = W(n, k, -1);
  assert.equal(v, n % 2 === 0 && k % 2 ? 0 : choose(n >> 1, k >> 1));
  assert.equal(v, w.filter((a) => a.join() === [...a].reverse().join()).length);
  const swap = (a) => { const i = range(n >> 1).find((j) => a[2 * j] !== a[2 * j + 1]); if (i === undefined) return null; const b = [...a]; [b[2 * i], b[2 * i + 1]] = [a[2 * i + 1], a[2 * i]]; return b; };
  for (const a of w) { const b = swap(a); if (b) assert.equal(Math.abs(X.disorder(a) - X.disorder(b)), 1); else assert.equal(X.disorder(a) % 2, 0); assert.equal(X.disorder([...a].reverse().map((x) => 1 - x)), X.disorder(a)); }
}
const closed = (n) => { // all closed sets of patterns on n lamps, as sorted lists of numbers
  const seen = new Map([["0", [0]]]);
  for (const [, C] of seen) for (let v = 1; v < 1 << n; v++) if (!C.includes(v)) { const D = [...C, ...C.map((x) => x ^ v)].sort((a, b) => a - b); seen.set(D.join(), D); }
  return [...seen.values()];
};
for (const n of [1, 2, 3, 4]) for (const k of range(n + 1)) assert.equal(closed(n).filter((C) => C.length === 2 ** k).length, W(n, k, 2));
assert.equal(W(4, 2, 2), 35);
const G = range(9).map((n) => sum(range(n + 1).map((k) => W(n, k, 2))));
eq(G.slice(0, 5), [1, 2, 5, 16, 67]);
for (let n = 1; n < 8; n++) assert.equal(G[n + 1], 2 * G[n] + (2 ** n - 1) * G[n - 1]);

// ---- dives and fingers ----
let mean = 0, done = 0, count = 0; const values = new Set();
(function go(rows, w, p) { const f = X.free(rows); if (rows.length === 8) { mean += p * w; done += p; count++; values.add(w); return; } for (const r of f) go([...rows, r], w * f.length, p / f.length); })([], 1, 1);
assert(Math.abs(mean - 92) < 1e-9 && count === 92 && Math.round(100 * done) === 13 && Math.min(...values) === 360);
let law = [1]; // chances of c fingers after n cars
for (let n = 1; n < 200; n++) {
  const next = Array(law.length + 1).fill(0);
  law.forEach((p, c) => { next[c] += p * (1 - 2 ** -c); next[c + 1] += p * 2 ** -c; });
  law = next;
  const m = (f) => sum(law.map((p, c) => p * f(c)));
  assert(Math.abs(m((c) => 2 ** c - 1) - n) < 1e-6 && Math.abs(m((c) => (2 ** c - 1 - n) ** 2) - (n * (n - 1)) / 2) < 1e-4);
}

// ---- fair matchings ----
const group = [[0, 1, 2], ...Object.values(X.names), [2, 0, 1]];
const every = X.six.length && (function perms(n) { return n ? perms(n - 1).flatMap((p) => range(n).map((i) => [...p.slice(0, i), n - 1, ...p.slice(i)])) : [[]]; })(6);
assert.equal(every.filter((m) => group.every((r) => X.kept(m, r).every(Boolean))).length, 0);
eq(Object.values(X.names).map((r) => Math.max(...every.map((m) => X.kept(m, r).filter(Boolean).length))), [4, 4, 4, 3]);
eq(X.six.map((_, i) => X.exchange([0, 1, 2], i)), range(6));

// ---- the problems ----
for (let n = 1; n < 12; n++) {
  const a = ordered(n).filter((s) => s.every((m) => m < 3)), b = ordered(n + 1).filter((s) => s.every((m) => m % 2)), c = ordered(n + 2).filter((s) => s.every((m) => m > 1));
  const B = b.map((s) => s.flatMap((m) => [1, ...Array((m - 1) / 2).fill(2)]).slice(1)), C = c.map((s) => s.flatMap((m) => [2, ...Array(m - 2).fill(1)]).slice(1));
  for (const Y of [B, C]) eq(new Set(Y.map(String)), new Set(a.map(String))), assert.equal(Y.length, a.length);
  if (n === 4) assert.equal(a.length, 5);
}
for (let n = 1; n < 21; n++) {
  const list = parts(n), move = (s) => { const a = Math.max(0, ...s.filter((m) => m % 2 === 0)), b = Math.max(0, ...s.filter((m, i) => s.indexOf(m) !== i)); return !a && !b ? null : 2 * b > a ? X.join(s, s.indexOf(b), s.lastIndexOf(b)) : X.halve(s, s.indexOf(a)); };
  for (const s of list) { const t = move(s); if (t) assert.equal(Math.abs(t.length - s.length), 1), eq(move(t), s); else assert(X.different(s) && s.every((m) => m % 2)); }
  assert.equal(Math.abs(sum(list.map((s) => (-1) ** s.length))), list.filter((s) => X.different(s) && s.every((m) => m % 2)).length);
}
console.log("counting-means: all right");
