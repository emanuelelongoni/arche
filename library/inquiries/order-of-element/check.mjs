// By numbers: what the pieces and the text say.
import assert from "node:assert/strict";
import * as X from "./math.js";
const eq = assert.deepEqual, upto = (n) => [...Array(n).keys()], from = (a, b) => upto(b - a + 1).map((x) => x + a);
const P = from(2, 700).filter(X.prime);
// decimals
eq([1, 3, 2, 6, 4, 5].map((k) => k * 142857), [142857, 428571, 285714, 857142, 571428, 714285]), eq(7 * 142857, 999999);
eq(X.digits(1, 7), "142857"), eq(X.digits(1, 13), "076923"), eq(X.digits(2, 13), "153846"), eq(X.digits(1, 17), "0588235294117647"), eq(X.digits(1, 21), "047619"), eq(X.digits(3, 7), "428571");
eq(X.rings(13).map((r) => r.join()), ["1,10,9,12,3,4", "2,7,5,11,6,8"]);
for (const p of [7, 17, 19, 23]) eq(X.order(10, p), p - 1);
for (const p of P) if (p !== 2 && p !== 5) {
  const k = X.order(10, p);
  eq((p - 1) % k, 0), assert(X.rings(p).every((r) => r.length === k));
  if (p < 120) for (const m of from(1, p - 1)) { // halves and thirds
    const d = X.digits(m, p), cut = (n) => upto(n).map((i) => BigInt(d.slice((i * k) / n, ((i + 1) * k) / n))).reduce((a, b) => a + b), nines = (n) => 10n ** BigInt(k / n) - 1n;
    if (k % 2 === 0) eq(cut(2), nines(2));
    if (k % 3 === 0) assert(cut(3) === nines(3) || cut(3) === 2n * nines(3));
  }
}
eq(P.filter((p) => p !== 2 && p !== 5 && X.order(10, p) <= 6).map((p) => [p, X.order(10, p)]), [[3, 1], [7, 6], [11, 2], [13, 6], [37, 3], [41, 5], [101, 4], [271, 5]]);
eq([47 + 619, 1000 % 21, 169 % 21, 14 + 28 + 57, 42 + 85 + 71], [666, 13, 1, 99, 198]);
// factors
eq(23 * 89, 2047), eq([53, 79].map((q) => 8191 % q > 0), [true, true]), assert(X.prime(8191) && X.prime(131071));
eq(from(1, 3).map((k) => 26 * k + 1).filter(X.prime), [53, 79]), eq(from(1, 10).map((k) => 34 * k + 1).filter((q) => X.prime(q) && q <= 362), [103, 137, 239, 307]);
for (const p of [11, 13, 17, 19, 23, 29, 37]) { eq(X.root(p), Number((() => { let r = BigInt(Math.floor(Math.sqrt(2 ** p))); const n = 2n ** BigInt(p) - 1n; while (r * r > n) r--; while ((r + 1n) ** 2n <= n) r++; return r; })())); for (const q of P) if (q > 2 && X.power(2, p, q) === 1) eq(q % p, 1); }
eq(from(1, 10).map((k) => 64 * k + 1).filter(X.prime).slice(0, 5), [193, 257, 449, 577, 641]), eq(641 * 6700417, 2 ** 32 + 1), eq(X.order(2, 641), 64);
// every length: P is a whole number, its new primes have the order k, and at most one old prime is left
{
  const G = (a, b) => (b ? G(b, a % b) : a), pw = (b, e, n) => { let r = 1n; for (b %= n; e; e >>= 1n, b = (b * b) % n) if (e & 1n) r = (r * b) % n; return r; };
  for (const k of from(2, 120)) {
    const rs = P.filter((r) => k % r === 0); let up = 1n, down = 1n, f = k;
    for (const r of rs) f = (f / r) * (r - 1);
    for (const i of upto(1 << rs.length)) { const in_ = rs.filter((_, j) => (i >> j) & 1), v = 10n ** BigInt(k / in_.reduce((a, b) => a * b, 1)) - 1n; in_.length % 2 ? (down *= v) : (up *= v); }
    eq(up % down, 0n); const p = up / down, q = BigInt(rs.at(-1)); assert(9n * p >= 8n * 10n ** BigInt(f));
    const rest = p % q ? p : p / q; assert(rest > 1n && rest % q);
    for (const r of rs) eq(G(rest, 10n ** BigInt(k / r) - 1n), 1n); // no factor of rest has a smaller order
  }
  const n = (10n ** 19n - 1n) / 9n; // a prime: the test to these twelve bases decides below 3.3e24
  let d = n - 1n, s = 0; while (!(d & 1n)) (d >>= 1n), s++;
  for (const a of [2n, 3n, 5n, 7n, 11n, 13n, 17n, 19n, 23n, 29n, 31n, 37n]) { let x = pw(a, d, n), ok = x === 1n || x === n - 1n; for (let i = 1; i < s && !ok; i++) ok = (x = (x * x) % n) === n - 1n; assert(ok); }
  assert(from(1, 60).every((k) => k === 1 || k === 6 || P.some((q) => q > 2 && X.order(2, q) === k) || k > 10));
}
// one long element
eq(upto(8).map((i) => X.power(3, 2 ** i, 257)), [3, 9, 81, 136, 249, 64, 241, 256]);
eq(X.power(3, 32768, 65537), 65536);
for (const n of from(2, 200)) eq(upto(n).some((a) => X.gcd(a, n) === 1 && (n === 2 || X.order(a, n) === n - 1)), X.prime(n));
for (const p of P) if (p > 2 && p < 130) eq(X.list(p).at(-1) === 0n, [3, 5, 7, 13, 17, 19, 31, 61, 89, 107, 127].includes(p));
eq(X.list(31).slice(0, 4), [4n, 14n, 194n, 37634n]);
// the cat
for (const N of [7, 10, 20, 34, 41]) {
  let p = X.drawing(N), k = 0; const o = String(p);
  do (p = X.step(p, N)), k++; while (String(p) !== o);
  eq(k, X.period(N));
}
const fib = (N) => { let [a, b, k] = [1 % N, 1 % N, 1]; while (a || b !== 1 % N) [a, b, k] = [b, (a + b) % N, k + 1]; return k; };
for (const N of from(3, 200)) { assert(fib(N) === 2 * X.period(N) && X.period(N) <= 3 * N); }
eq([fib(10), fib(2), fib(5), X.period(10), X.period(150), X.period(74), X.period(2)], [60, 3, 20, 30, 300, 114, 3]);
const half = (N) => { let [a, b, c, d] = [1, 0, 0, 1]; for (let i = 0; i < X.period(N) / 2; i++) [a, b, c, d] = [(2 * a + c) % N, (2 * b + d) % N, (a + c) % N, (b + d) % N]; return a === N - 1 && d === N - 1 && !b && !c; };
for (const N of [...P.filter((q) => q < 200), 74]) if (X.period(N) % 2 === 0) assert(half(N), N);
// rules that return, and the law on 1, 2, 3, 4, 6 for all small tables
const backAfter = (key, x, y) => { const r = X.row(key, x, y, 40); return r.findIndex((v, i) => i && v === x && r[i + 1] === y); };
for (const x of from(-9, 9)) for (const y of from(-9, 9)) if (x || y) { eq([backAfter("three", x, y), backAfter("four", x, y), backAfter("six", x, y)], [3, 4, 6]); eq(9 % backAfter("nine", x, y), 0); }
eq(X.row("golden", 0, 1, 24).at(-1), 28657);
{
  const mul = (A, B) => [A[0] * B[0] + A[1] * B[2], A[0] * B[1] + A[1] * B[3], A[2] * B[0] + A[3] * B[2], A[2] * B[1] + A[3] * B[3]], found = new Set(), r = from(-4, 4);
  for (const a of r) for (const b of r) for (const c of r) for (const d of r) if (Math.abs(a * d - b * c) === 1) { const A = [a, b, c, d]; let B = A; for (let k = 1; k <= 30; k++, B = mul(B, A)) if (String(B) === "1,0,0,1") { found.add(k); break; } }
  eq([...found].sort(), [1, 2, 3, 4, 6]);
}
{ let [x, y] = [0.7, 2.9]; const o = [x, y]; for (let i = 0; i < 5; i++) [x, y] = [y, (1 + y) / x]; assert(Math.abs(x - o[0]) + Math.abs(y - o[1]) < 1e-12); let w = [1, 5, -3, 7]; for (let i = 0; i < 5; i++) w = [...w.slice(1), -w.reduce((a, b) => a + b)]; eq(w, [1, 5, -3, 7]); }
// two elements of order 2: exchanges of a polygon
for (const n of from(2, 9)) { const p = 2 * n, A = upto(p).map((x) => X.mod(-x, p)), B = upto(p).map((x) => X.mod(2 - x, p)), s = new Set([String(upto(p))]); for (const g of s) for (const f of [A, B]) s.add(String(g.split(",").map((x) => f[x]))); eq(s.size, 2 * n); }
// three orders
for (const k of from(2, 9)) for (const m of from(2, 9)) for (const n of from(2, 9)) { const t = X.triple(k, m, n); eq([X.size(t.a, t.p), X.size(t.b, t.p), X.size(t.ab, t.p)], [k, m, n]); assert([t.a, t.b, t.ab].every((A) => X.mod(A[0] * A[3] - A[1] * A[2], t.p) === 1)); }
// cubes: tables with three rows modulo 3
{
  const mul = ([x, y, z], [u, v, w]) => [(x + u) % 3, (y + v) % 3, (z + w + x * v) % 3], all = upto(27).map((i) => [i % 3, Math.floor(i / 3) % 3, Math.floor(i / 9)]);
  for (const g of all) eq(mul(g, mul(g, g)), [0, 0, 0]);
  const s = new Set(["0,0,0"]); for (const k of s) for (const g of [[1, 0, 0], [0, 1, 0]]) s.add(String(mul(k.split(",").map(Number), g)));
  eq(s.size, 27);
}
// the switches: each undoes itself, bc = d and so on, and they are the maps of the atom
{
  const rows = (L) => upto(1 << L).map((i) => upto(L).map((k) => (i >> k) & 1));
  const old = { a: (r) => (r.length ? [1 - r[0], ...r.slice(1)] : r), b: (r) => (!r.length ? r : r[0] ? [1, ...old.c(r.slice(1))] : [0, ...old.a(r.slice(1))]), c: (r) => (!r.length ? r : r[0] ? [1, ...old.d(r.slice(1))] : [0, ...old.a(r.slice(1))]), d: (r) => (!r.length ? r : r[0] ? [1, ...old.b(r.slice(1))] : r) };
  for (const r of rows(8)) { for (const s of "abcd") eq(X.flip(s, r), old[s](r)), eq(X.run(s + s, r), r); eq(X.run("bc", r), X.run("d", r)), eq(X.run("cd", r), X.run("b", r)), eq(X.run("db", r), X.run("c", r)); }
  for (const w of ["ab", "ac", "ad", "abac", "abacad", "abcabd", "acabacad"]) eq(Math.log2(X.back(w)) % 1, 0);
}
// the problems
eq([X.power(7, 4, 100), 823543 % 4, X.power(7, 823543, 100), X.power(7, 343, 100)], [1, 3, 43, 43]), eq(7 * 15873, 111111), eq(X.order(10, 81), 9);
eq(239 * 4649, 1111111), eq(from(1, 17).map((k) => 14 * k + 1).filter(X.prime), [29, 43, 71, 113, 127, 197, 211, 239]), assert(X.prime(4649) && 4649 % 29 && 4649 % 43);
console.log("order-of-element: right");
