// By numbers: what the pieces and the text say.
import assert from "node:assert/strict";
import * as X from "./math.js";
const ok = assert, same = assert.deepEqual, near = (a, b, e = 1e-9) => ok(Math.abs(a - b) < e, `${a} ${b}`);

// digits
same([X.common(0, 30), X.common(1, 30)], [7, 30]);
same([X.shown(0, 0, 8), X.shown(0, 1, 8)], [["18.", "36596383"], ["18.", "36596384"]]);
near((Math.sqrt(3) + Math.sqrt(7)) ** 2, 10 + Math.sqrt(84));

// three kinds of steps: only zero gives zero
for (let x = -15; x <= 15; x++) for (let y = -15; y <= 15; y++) for (let z = -15; z <= 15; z++) if (x || y || z) ok(Math.abs(X.total([x, y, z])) > 1e-3);

// scales: equal exactly if the lists are, and the product is the whole number
let pairs = 0;
for (let a = 1; a <= 50; a += 3) for (let b = a; b <= 50; b += 4) for (let c = 1; c <= 50; c += 5) for (let d = c; d <= 50; d += 7) {
  const t = [[1, a], [1, b], [-1, c], [-1, d]], v = Math.sqrt(a) + Math.sqrt(b) - Math.sqrt(c) - Math.sqrt(d), l = X.list(t);
  ok((l.size === 0) === Math.abs(v) < 1e-9);
  if (!l.size) continue;
  const [n, p] = X.product(t), f = X.patterns([a, b, c, d]).reduce((s, e) => s * (e[0] * Math.sqrt(a) + e[1] * Math.sqrt(b) - e[2] * Math.sqrt(c) - e[3] * Math.sqrt(d)), 1);
  ok(p !== 0n && n <= 16), near(f / Number(p), 1, 1e-4), ok(Math.abs(v) >= (4 * Math.sqrt(50)) ** (1 - 2 ** 4)), pairs++;
}
ok(pairs > 1000);
same(X.product([[1, 10], [1, 11], [-1, 5], [-1, 18]]), [8, 16n]);
same(X.list([[1, 2], [1, 32], [-1, 8], [-1, 18]]).size, 0);
same(X.product([[1, 10], [1, 51], [1, 65], [-1, 20], [-1, 28], [-1, 74]])[0], 64);
ok(63 * Math.log10(6 * Math.sqrt(74)) < 108.5 && 63 * Math.log10(6 * Math.sqrt(74)) > 107);
ok(Math.sqrt(10) + Math.sqrt(11) + Math.sqrt(5) + Math.sqrt(18) < 13);

// the eight relatives of √2 + √3 + √5
let P = [new Map([[1, 1n]])];
for (const e of X.patterns([2, 3, 5])) {
  const r = X.list(e.map((s, i) => [-s, [2, 3, 5][i]])), Q = Array.from({ length: P.length + 1 }, () => new Map());
  P.forEach((c, i) => { for (const [d, v] of c) Q[i + 1].set(d, (Q[i + 1].get(d) ?? 0n) + v); for (const [d, v] of X.times(c, r)) Q[i].set(d, (Q[i].get(d) ?? 0n) + v); });
  P = Q;
}
same(P.map((c) => Number(c.get(1) ?? 0n)), [576, 0, -960, 0, 352, 0, -40, 0, 1]);
ok(P.every((c) => [...c].every(([d, v]) => d === 1 || v === 0n)));

// relatives of √1 + … + √n
const sieve = (n) => Array.from({ length: n - 1 }, (_, i) => i + 2).filter((p) => X.primes(p).length === 1 && X.primes(p)[0] === p);
for (let n = 2; n <= 13; n++) {
  const all = Array.from({ length: n }, (_, i) => i + 1), v = X.patterns(all).map((e) => e.reduce((s, x, i) => s + x * Math.sqrt(i + 1), 0)).sort((a, b) => a - b);
  same(v.length, 2 ** sieve(n).length);
  for (let i = 1; i < v.length; i++) ok(v[i] - v[i - 1] > 1e-9);
}

// nested roots
for (let a = 1; a <= 12; a++) for (let b = 1; b <= 144; b++) {
  const s = X.sides(a, b);
  if (!s) { ok(a * a < b); continue; }
  near(s[0] + s[1], a), near(4 * s[0] * s[1], b, 1e-6), near(Math.sqrt(s[0]) + Math.sqrt(s[1]), Math.sqrt(a + Math.sqrt(b)), 1e-6);
}
ok(X.nestedSays(3, 5).includes("\\tfrac{5}2") && X.nestedSays(3, 2).includes("not a square"));
const c = Math.cbrt(2);
near(Math.cbrt(c - 1), Math.cbrt(1 / 9) - Math.cbrt(2 / 9) + Math.cbrt(4 / 9));
near((1 - c + c * c) ** 3, 9 * (c - 1));

// back from a mixture
for (let u = -5; u <= 5; u++) for (let v = -5; v <= 5; v++) {
  const s = X.back(u, v), b = u * c + v * c * c;
  if (!u && !v) { ok(!s); continue; }
  near((s[0][0] + s[0][1] * b + s[0][2] * b * b) / s[1], c);
  ok(s[1] > 0);
}
same(X.back(1, 1), [[-4, -1, 1], 1]);

// coins in a bag: the lightest heaviest coin, by trying all choices
const apart = (w, h) => [...X.totals(w, h).values()].every((b) => b.length === 1);
const exists = (k, h, top) => { const go = (s, from) => (s.length === k - 1 ? apart([...s, top], h) : Array.from({ length: top - from }, (_, i) => from + i).some((x) => apart([...s, x], h) && go([...s, x], x + 1))); return go([], 1); };
for (const k of [3, 4, 5]) { for (let top = k; top < X.LIGHTEST[k]; top++) ok(!exists(k, 3, top)); ok(exists(k, 3, X.LIGHTEST[k])); }
ok(apart([1, 4, 16, 64, 256], 3)); ok(!apart([1, 2, 3, 4], 3));
same(X.bags([1, 2, 3, 4]).length, 20); same(X.bags([1, 2, 3, 4, 5]).length, 35);
ok(101 ** 3 / 18 > 57000); same((4n ** 99n).toString().length, 60);
// the weights from fields: z^h = c[0] + c[1] z + ..., for prime q
const field = (q, c) => {
  const h = c.length, pow = [[1, ...Array(h - 1).fill(0)]];
  for (;;) { const v = pow.at(-1), top = v[h - 1], w = c.map((x, i) => ((i ? v[i - 1] : 0) + top * x) % q); if (w.every((x, i) => x === (i ? 0 : 1)) || pow.length >= q ** h) break; pow.push(w); }
  return pow.length === q ** h - 1 ? pow : null;
};
const weights = (q, pow) => Array.from({ length: q }, (_, a) => pow.findIndex((v) => v[0] === a && v[1] === 1 && v.slice(2).every((x) => !x)));
{ const pow = field(5, [2, 1, 0]), w = weights(5, pow); same(w, [1, 105, 3, 8, 49]); ok(apart(w, 3)); same(pow[53], [2, 4, 1]); same(w[0] + w[2] + w[4], 53); ok(X.totals(w, 3).has(3)); }
const lists = (q, h) => (h ? lists(q, h - 1).flatMap((l) => Array.from({ length: q }, (_, a) => [...l, a])) : [[]]);
for (const [q, h] of [[3, 2], [5, 2], [7, 2], [3, 3], [5, 3], [7, 3], [3, 4], [5, 4]]) {
  const pow = lists(q, h).filter((c) => c[0]).map((c) => field(q, c)).find(Boolean), w = weights(q, pow), N = q ** h - 1, seen = new Set();
  const all = X.bags(w, h);
  for (const b of all) seen.add(b.reduce((x, y) => x + y, 0) % N);
  same(seen.size, all.length);
  // with at most h - 1 coins, also nobody knowing how many
  const few = new Set(); let n = 0;
  for (let j = 0; j < h; j++) for (const b of X.bags(w, j)) { few.add(b.reduce((x, y) => x + y, 0)); n++; }
  same(few.size, n);
}
// two that come from one
for (const t of [2, 3, 0.5, -1.7]) near((t ** 3 - t) ** 2, (t * t + 1 - 1) * (t * t + 1 - 2) ** 2, 1e-9);
// a whole way home is even
for (let a = -20; a <= 20; a++) for (let b = -20; b <= 20; b++) { const m = Math.hypot(a, b); if (Number.isInteger(m)) ok((m + a + b) % 2 === 0); }
