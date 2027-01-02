// By numbers: what the pieces and the text say.
import assert from "node:assert/strict";
import * as X from "./math.js";
const R = (n) => Array.from({ length: n }, (_, i) => i), eq = assert.equal, same = assert.deepEqual, gcd = (a, b) => (b ? gcd(b, a % b) : a), lcm = (a, b) => (a * b) / gcd(a, b);
const lists = (n, k) => R(n ** k).map((v) => R(k).map((i) => Math.floor(v / n ** i) % n));

// sand: the order does not matter
for (const n of [2, 3]) for (let t = 0; t < 200; t++) {
  const p = R(n * n).map(() => Math.floor(Math.random() * 9)), last = (q) => q.findLastIndex((v) => v > 3);
  same(X.settle(p, n), X.settle(p, n, last));
}
const all = lists(4, 4), key = String, add = (p, q) => X.sum(p, q, 2);
const back = all.filter((k) => all.every((p) => true) && true).filter((k) => { const d = k; return returning(d); });
function returning(k) { const full = [3, 3, 3, 3]; return all.some((q) => key(add(full, q)) === key(k)); } // reached from the full board, which is reached from everywhere
eq(back.length, 192);
same(X.nothing(2), [2, 2, 2, 2]);
same(X.nothing(3), [2, 1, 2, 1, 0, 1, 2, 1, 2]);
for (const k of back) same(add(k, [2, 2, 2, 2]), k);
for (const p of all) if (X.grains(p)) for (const q of all.slice(0, 64)) assert(X.grains(add(p, q)) > 0);
for (const p of all) for (const q of [[2, 2, 2, 2]]) eq(key(add(p, q)) === key(p), back.some((k) => key(k) === key(p)));
same(X.settle([6, 6, 6, 6], 2).p, [2, 2, 2, 2]);
eq(back.some((k) => key(k) === "3,2,2,1"), true);
same(X.sum([3, 2, 3, 2, 1, 2, 3, 2, 3], X.nothing(3), 3), [3, 2, 3, 2, 1, 2, 3, 2, 3]);
// two clocks
eq(new Set(back.map((k) => key(X.hours(k)))).size, 192);
for (const p of all) for (const f of R(4)) same(X.hours(p), X.hours(X.topple(p.map((v) => v + 24), 2, f)));
for (let t = 0; t < 400; t++) { const [p, q] = [0, 1].map(() => all[Math.floor(Math.random() * 256)]), [u, v, w] = [p, q, add(p, q)].map(X.hours); same(w, [(u[0] + v[0]) % 24, (u[1] + v[1]) % 8]); }
// digits
for (const a of [2, 4, 6, 8]) eq((6 * a) % 10, a);
for (const k of [1, 2, 3, 4]) eq(R(10 ** k).filter((e) => (e * e) % 10 ** k === e).length, 4);
same(R(100).filter((e) => (e * e) % 100 === e), [0, 1, 25, 76]);
same(R(1000).filter((e) => (e * e) % 1000 === e), [0, 1, 376, 625]);
for (let n = 2; n <= 40; n++) for (let a = 0; a < n; a++) { const w = X.powers(a, n); assert(w.tail <= 5); eq(w.list.slice(w.tail).filter((v) => (v * v) % n === v).length, 1); eq(w.list.includes(undefined), false); }
for (let n = 2; n <= 200; n++) { const sf = !R(n).some((p) => p > 1 && n % (p * p) === 0); eq(R(n).every((a) => X.powers(a, n).tail === 0), sf); }
// colourings of twelve numbers, as partitions: clock six, larger one 2^(n-1)
const parts = (n) => { const out = []; const go = (c, k) => { if (c.length === n) return void out.push(c); for (let i = 0; i <= k; i++) go([...c, i], Math.max(k, i + 1)); }; go([], 0); return out; };
const ok = (c, of) => { const s = {}; return c.every((_, a) => c.every((_, b) => { const k = c[a] + " " + c[b], v = c[of(a, b)]; return (s[k] ??= v) === v; })); };
for (const n of [4, 6, 8]) { const P = parts(n); eq(P.filter((c) => ok(c, (a, b) => (a + b) % n)).length, R(n).filter((d) => n % (d + 1) === 0).length); eq(P.filter((c) => ok(c, Math.max)).length, 2 ** (n - 1)); }
for (const d of [1, 2, 3, 4]) eq(X.clash(R(12).map((i) => i % d), X.WAYS[0].of), null);
assert(X.clash(R(12).map((i) => (i < 6 ? 0 : 1)), X.WAYS[0].of));
for (const w of X.WAYS) for (let t = 0; t < 300; t++) { const c = R(12).map(() => Math.floor(Math.random() * 3)), b = X.clash(c, w.of); eq(!b, ok(c, w.of)); if (b) { const [[a, x], [u, v]] = b; eq(c[a], c[u]); eq(c[x], c[v]); assert(c[w.of(a, x)] !== c[w.of(u, v)]); } }
// one, two, many: congruences of 1, 2, 3, ... seen up to 9 with threshold
{ const s = 3, p = 1, c = (x) => (x < s ? x : s + ((x - s) % p)); for (const a of R(9)) for (const b of R(9)) eq(c(a + 1 + b + 1), c(c(a + 1) + c(b + 1))); }
// cubes
{
  let latin = 0;
  for (const v of lists(3, 9)) { const on = Array(27).fill(false); v.forEach((z, i) => (on[3 * i + z] = true)); if (X.shadows(on).flat().every(Boolean)) latin++; }
  eq(latin, 12);
  const on = R(27).map((i) => (Math.floor(i / 9) + Math.floor(i / 3) + i) % 3 === 0);
  eq(on.filter(Boolean).length, 9); eq(X.shadows(on).flat().every(Boolean), true);
}
// the middle: for lists of length three over 1, 2 all closed sets are told apart by their shadows; over 1, 2, 3 samples
{
  const mid = (a, b, c) => a.map((_, i) => [a[i], b[i], c[i]].sort()[1]);
  const close = (S) => { for (let more = true; more; ) { more = false; const L = [...S.values()]; for (const a of L) for (const b of L) for (const c of L) { const v = mid(a, b, c); if (!S.has(key(v))) S.set(key(v), v), (more = true); } } return S; };
  const shade = (S) => [[0, 1], [0, 2], [1, 2]].map(([i, j]) => [...new Set([...S.values()].map((v) => `${v[i]}${v[j]}`))].sort().join(" ")).join("|");
  const seen = new Map();
  for (const [n, many] of [[2, 256], [3, 1500]]) for (let t = 0; t < many; t++) {
    const P = lists(n, 3), T = close(new Map(P.filter((_, i) => (n === 2 ? (t >> i) & 1 : Math.random() < 0.15)).map((v) => [key(v), v]))), k = shade(T), v = [...T.keys()].sort().join(";");
    if (seen.has(k)) eq(seen.get(k), v); else seen.set(k, v);
  }
}
// networks
eq(X.unsorted([[0, 1], [1, 2], [0, 1]], 3).length, 0);
const five = [[0, 1], [2, 3], [0, 2], [1, 3], [1, 2]];
eq(X.unsorted(five, 4).length, 0);
const perms = (v) => (v.length ? v.flatMap((x, i) => perms([...v.slice(0, i), ...v.slice(i + 1)]).map((w) => [x, ...w])) : [[]]);
for (const n of [3, 4]) { const P = []; for (let i = 0; i < n; i++) for (let j = i + 1; j < n; j++) P.push([i, j]); const k = n === 3 ? 3 : 5;
  eq(lists(P.length, k - 1).some((v) => !X.unsorted(v.map((i) => P[i]), n).length), false);
  for (let t = 0; t < 400; t++) { const net = R(k + 1).map(() => P[Math.floor(Math.random() * P.length)]); eq(!X.unsorted(net, n).length, perms(R(n)).every((v) => X.rising(X.run(net, v)))); } }
// only neighbours: the reversed input decides
for (const n of [3, 4, 5]) for (let t = 0; t < 500; t++) { const net = R(n * 2 + 2).map(() => { const i = Math.floor(Math.random() * (n - 1)); return [i, i + 1]; }); eq(X.rising(X.run(net, R(n).reverse())), !X.unsorted(net, n).length); }
// gcd and lcm
for (const [a, b, c] of lists(30, 3).filter((_, i) => i % 7 === 0).map((v) => v.map((x) => x + 1))) { const g3 = (x, y, z) => gcd(gcd(x, y), z), l3 = (x, y, z) => lcm(lcm(x, y), z); eq(g3(lcm(a, b), lcm(b, c), lcm(c, a)), l3(gcd(a, b), gcd(b, c), gcd(c, a))); }
eq(lcm(2, gcd(1, 1)), 2); eq(gcd(lcm(2, 1), 1), 1);
eq(R(16).reduce((p, i) => p * (i + 1), 1) > 2e13, true); eq(2 ** 16, 65536);
// rings
for (let a = 1; a < 9; a++) for (let b = 1; b < 9; b++) { const seen = new Set(); let k = 0; for (let x = 0; x < a; x++) for (let y = 0; y < b; y++) if (!seen.has(key([x, y]))) { const w = X.walk(x, y, a, b); w.forEach((v) => seen.add(key(v))); eq(w.length, lcm(a, b)); k++; } eq(k, gcd(a, b)); }
// five things: no map to 0, 1 but the two constant ones
{ const T = ["0", "p", "q", "r", "1"], below = (x, y) => x === y || x === "0" || y === "1", meet = (x, y) => (below(x, y) ? x : below(y, x) ? y : "0"), join = (x, y) => (below(x, y) ? y : below(y, x) ? x : "1");
  const good = lists(2, 5).filter((h) => T.every((x, i) => T.every((y, j) => h[T.indexOf(meet(x, y))] === Math.min(h[i], h[j]) && h[T.indexOf(join(x, y))] === Math.max(h[i], h[j]))));
  eq(good.length, 2); }
// sand on a strip: n + 1 returning boards, a clock with n + 1 hours
for (const n of [2, 3, 4, 5, 6]) {
  const settle = (p) => { p = [...p]; for (let i; (i = p.findIndex((v) => v > 1)) >= 0; ) { p[i] -= 2; if (i) p[i - 1]++; if (i < n - 1) p[i + 1]++; } return p; }, B = lists(2, n), full = Array(n).fill(1);
  const K = new Set(B.map((q) => key(settle(q.map((v, i) => v + full[i]))))), h = (p) => p.reduce((s, v, i) => s + (i + 1) * v, 0) % (n + 1);
  eq(K.size, n + 1); eq(new Set([...K].map((k) => h(k.split(",").map(Number)))).size, n + 1);
}
// numbers with every clock: 1 on clocks with 2^k hours, 0 on odd ones
{ const r = (n) => { let t = 1; while (n % (2 * t) === 0) t *= 2; const u = n / t; return R(n).find((x) => x % t === 1 % t && x % u === 0); }; for (let n = 1; n < 80; n++) for (let d = 1; d <= n; d++) if (n % d === 0) eq(r(n) % d, r(d)); }
// what the pieces say
assert(X.sandSays([3, 2, 2, 1], [2, 2, 2, 2], 2).endsWith("again!"));
eq(X.clocksSay([2, 2, 2, 2]).endsWith("top!"), true);
console.log("structures: all numbers right");
