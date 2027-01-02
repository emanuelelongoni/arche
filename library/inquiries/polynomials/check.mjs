// By numbers: what the pieces and the text say.
import assert from "node:assert/strict";
import * as X from "./math.js";
const same = assert.deepEqual, ok = assert;
const prod = (l) => l.reduce((a, b) => a * b, 1);

// seams
for (let n = 1; n <= 12; n++) for (const s of [1, -1]) {
  const f = X.seams(n, s), target = [s, ...Array(n - 1).fill(0), 1];
  same(f.reduce(X.times, [1]).map((a) => a + 0), target);
  ok((f.length === 1) === (s > 0 ? [1, 2, 4, 8].includes(n) : n === 1));
  if (s < 0) ok(f.length === X.divisors(n).length);
  for (const x of [2, 3, 10]) {
    const v = x ** n + s;
    ok(v <= Number.MAX_SAFE_INTEGER && prod(X.primes(v)) === v && prod(f.map((c) => X.value(c, x))) === v, `${n} ${s} ${x}`);
  }
}
for (let n = 1; n < 105; n++) ok(X.cyclotomic(n).every((a) => Math.abs(a) <= 1));
ok(X.cyclotomic(105).includes(-2));
same([1001, 1000001, 10001, 111111, 2 ** 11 - 1].map(X.primes), [[7, 11, 13], [101, 9901], [73, 137], [3, 7, 11, 13, 37], [23, 89]]);
ok(2n ** 58n + 1n === 5n * 107367629n * 536903681n && 5 * 107367629 === 536838145 && 536838145 === 2 ** 29 - 2 ** 15 + 1 && 536903681 === 2 ** 29 + 2 ** 15 + 1);
same([107367629, 536903681].map((p) => X.primes(p).length), [1, 1]);
ok((2n ** 32n + 1n) % 641n === 0n);
same([1, 2, 4, 8, 16].map((n) => X.primes(2 ** n + 1).length), [1, 1, 1, 1, 1]);

// seams for some numbers
for (const { a } of X.PLUS) for (let x = 1; x <= 100; x++) {
  const v = x * x + a * x + 1;
  if (X.kind(a, x) === "seam") { const s = Math.sqrt((2 - a) * x); ok(Number.isInteger(s) && (x + 1 - s) * (x + 1 + s) === v); }
}
same(X.PLUS.map(({ a }) => { const x = Array.from({ length: 100 }, (_, i) => i + 1).find((x) => X.kind(a, x) === "seam"); return [x, X.primes(x * x + a * x + 1).length]; }), [[2, 1], [3, 1], [1, 1]]);
ok(3 ** 9 + 1 === 28 * 19 * 37 && 10101 === 91 * 111);
same([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11].filter((n) => X.primes(n ** 4 + 4 ** n).length === 1), [1]);

// families: compared with a search for factors with whole coefficients
const zero = (c, t) => { for (let r = -60; r <= 60; r++) if (X.value(c, r) === 0) return true; return false; };
for (const t of X.RANGE) {
  const [a, b, c, d] = X.FAMILIES.map((f) => f.at(t));
  ok(a === zero([-t, 0, 1], t) && b === zero([1, -t, 0, 1], t));
  let four = false; // (X^2 + pX + q)(X^2 - pX + s)
  for (let p = 0; p <= 12; p++) for (let q = -60; q <= 60; q++) { const s = p * p - q; if (p * (s - q) === 0 && q * s === t) four = true; }
  ok(c === (four || zero([t, 0, 0, 0, 1], t)), `X^4 + ${t}`), ok(d === [-1, 0, 2].includes(t));
}
for (const p of [2]) for (let t = 1; t < 50; t += 2) ok(!X.FAMILIES[1].at(t));
for (let t = 2; t <= 50; t += 3) ok(!X.FAMILIES[0].at(t));

// most of them hold
for (const N of [4, 10, 25, 100, 400]) {
  let k = 0;
  for (let b = -N; b <= N; b++) for (let c = -N; c <= N; c++) k += X.apart(b, c);
  ok(k <= 2 * N + 1 + 4 * N * (1 + Math.log(N)), `${N}`);
}
// the number of irreducible polynomials on a clock is at least p^n / 2n
const mu = (n) => { const p = X.primes(n); return new Set(p).size < p.length ? 0 : (-1) ** p.length; };
for (const p of [2, 3, 5, 7]) for (let n = 1; n <= 12; n++) ok(X.divisors(n).reduce((s, d) => s + mu(d) * p ** (n / d), 0) / n >= p ** n / (2 * n));
{
  // coefficients 0 and 1, degree 10: 331 of 512 hold together. Search for factors of degree up to 5 by values is long, so divide by all candidates modulo nothing.
  const N = 10, bound = 4, hold = [];
  const target = Array.from({ length: 512 }, (_, i) => [1, ...Array.from({ length: 9 }, (_, k) => (i >> k) & 1), 1]);
  const vals = target.map((c) => [1, -1, 2, -2].map((x) => X.value(c, x))), broken = new Set();
  const rest = (a, b) => { const r = [...a]; for (let i = a.length - b.length; i >= 0; i--) { const q = r[i + b.length - 1]; if (q) b.forEach((v, j) => (r[i + j] -= q * v)); } return r.slice(0, b.length - 1).every((v) => v === 0); };
  const go = (c, deg) => {
    if (c.length < deg) { for (let v = -bound; v <= bound; v++) go([...c, v], deg); return; }
    const f = [...c, 1], w = [1, -1, 2, -2].map((x) => X.value(f, x));
    target.forEach((t, i) => { if (!broken.has(i) && w.every((v, k) => (v === 0 ? vals[i][k] === 0 : vals[i][k] % v === 0)) && rest(t, f)) broken.add(i); });
  };
  for (let deg = 1; deg <= 5; deg++) for (const e of [1, -1]) go([e], deg);
  same(512 - broken.size, 331);
}
const choose = (n, k) => { let c = 1; for (let i = 1; i <= k; i++) c = (c * (n - k + i)) / i; return c; };
for (let m = 1; m < 200; m++) ok(choose(2 * m, m) / 4 ** m < 1 / Math.sqrt(m));
{
  const n = 9; let k = 0;
  for (let i = 0; i < 2 ** (n - 1); i++) k += X.value([1, ...Array.from({ length: n - 1 }, (_, j) => (i >> j) & 1), 1], -1) === 0;
  same(k, choose(8, 4));
}

// outlines
const ways = X.SHAPES.map((s) => {
  const a = X.arrows(s.corners), all = [];
  const go = (t) => (t.length === a.length ? X.sum(a, t).every((v) => v === 0) && all.push(t) : Array.from({ length: a[t.length][2] + 1 }, (_, k) => go([...t, k])));
  go([]);
  for (const t of all) { const w = X.arrowsSay(s, t); ok(w.startsWith("Both") || w.startsWith("All")); }
  return all.length - 2;
});
same(ways, [1, 0, 2, 0]);
for (let i = 0; i < 300; i++) {
  // the outermost terms of a product never cancel: compare the largest value in some directions
  const any = () => Array.from({ length: 4 }, () => Array.from({ length: 4 }, () => Math.floor(Math.random() * 5) - 2));
  const f = any(), g = any(), h = new Map(), pts = (p) => p.flatMap((r, a) => r.flatMap((c, b) => (c ? [[a, b]] : [])));
  f.forEach((r, a) => r.forEach((u, b) => g.forEach((s, c) => s.forEach((v, d) => h.set(`${a + c},${b + d}`, (h.get(`${a + c},${b + d}`) ?? 0) + u * v)))));
  const H = [...h].filter(([, v]) => v).map(([k]) => k.split(",").map(Number));
  if (!pts(f).length || !pts(g).length) continue;
  for (const [u, v] of [[1, 0], [3, 1], [-2, 5], [-1, -1], [1, -4]]) { const top = (l) => Math.max(...l.map(([x, y]) => u * x + v * y)); ok(top(H) === top(pts(f)) + top(pts(g))); }
}

// tables
for (const t of X.TABLES) for (let i = 0; i < 200; i++) {
  const v = Array.from({ length: t.letters }, () => Math.floor(Math.random() * 19) - 9), p = t.parts(v), d = X.det(t.make(v));
  if (p) ok(prod(p) === d || (d === 0 && prod(p) === 0), t.name);
  if (t.letters === 3) { const [a, b, c] = v; ok(d === a ** 3 + b ** 3 + c ** 3 - 3 * a * b * c); }
}
same([64 - 27, X.det([[2, 1], [1, 3]])], [37, 5]);
same([1, 3, 9].map((n) => X.primes(4 ** n + 2 ** n + 1)), [[7], [73], [262657]]);
for (let n = 1; n <= 12; n++) ok(X.primes(4 ** n + 2 ** n + 1).length > 1 || [1, 3, 9].includes(n));
{
  let k = 0;
  for (let a = 1; a < 10; a++) for (let b = 1; b < 10; b++) for (let c = 1; c < 10; c++) k += X.square(b * b - 4 * a * c);
  ok(k <= 80 && 649 / 729 > 8 / 9);
}

// three ones; the average number of zeros; round numbers
for (let a = 2; a < 14; a++) for (let b = 1; b < a; b++) {
  const c = Array(a + 1).fill(0);
  c[a]++, c[b]++, c[0]++;
  for (let i = a; i >= 2; i--) (c[i - 1] -= c[i]), (c[i - 2] -= c[i]);
  ok((c[0] === 0 && c[1] === 0) === (a % 3 !== 0 && b % 3 !== 0 && a % 3 !== b % 3));
}
ok(110001 === 111 * 991);
{
  const round = new Set();
  for (let a = -40; a <= 40; a++) for (let b = a; b <= 40; b++) for (let c = b; c <= 40; c++) round.add(a ** 3 + b ** 3 + c ** 3 - 3 * a * b * c + 0);
  for (let n = -100; n <= 100; n++) ok(round.has(n) === (n % 3 !== 0 || n % 9 === 0), `${n}`);
}
// four points
for (const x of X.SOLUTIONS) {
  ok(x ** 4 - 7 * x * x - 6 * x === 0);
  for (let m = -11; m <= 5; m += 0.5) ok(X.under(m, x).some((y) => Math.abs(y - x * x) < 1e-6), `${m} ${x}`);
}
for (let m = -11; m <= 5; m += 0.5) {
  const d = X.det([[2 * m, 0, -6], [0, 2, -7 - m], [-6, -7 - m, 0]]);
  ok(d === -2 * m * (7 + m) ** 2 - 72 && (d === 0) === (String(m) in X.LINES));
  for (const e of X.ends(m)) { const y = X.under(m, e); ok(y && Math.abs(y[0] - y[1]) < 1e-3, `${m}`); }
}
for (const [m, f] of [[-1, (x, y) => (y - x - 6) * (y + x)], [-4, (x, y) => (y - 2 * x - 3) * (y + 2 * x)], [-9, (x, y) => (y - 3 * x) * (y + 3 * x + 2)]]) for (let x = -3; x < 4; x++) for (let y = -3; y < 4; y++) ok(f(x, y) === y * y - (7 + m) * y - 6 * x + m * x * x);
same(X.times([3, -2, 1], [-1, 2, 1]), [-3, 8, -2, 0, 1]);
ok(8051 === 97 * 83 && 9991 === 103 * 97);
