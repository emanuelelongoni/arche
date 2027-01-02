// By numbers: what the pieces and the text say.
import assert from "node:assert/strict";
import * as X from "./math.js";
const near = (a, b, e = 1e-9) => assert(Math.abs(a - b) < e, `${a} is not ${b}`);
const sum = (l) => l.reduce((a, b) => a + b, 0), up = (n, f) => sum(Array.from({ length: n }, (_, i) => f(i)));
const area = (f, a, b, n = 20000) => { const h = (b - a) / n; let s = f(a) + f(b); for (let i = 1; i < n; i++) s += (i % 2 ? 4 : 2) * f(a + i * h); return (s * h) / 3; };

// names
{
  let d = 0;
  for (let n = 0; n <= 60; n++) {
    near(d, n / (n + 1)), near(up(6000, (k) => X.chance(n, k)), 1, 1e-9), near(up(6000, (k) => k * X.chance(n, k)), 1, 1e-9);
    for (const k of [0, 1, 5]) near(X.more(n, k), 1 - up(k + 1, (j) => X.chance(n, j)), 1e-9);
    for (const M of [1, 6, 36]) near(X.under(n, M), up(6000, (k) => Math.min(k, M) * X.chance(n, k)), 1e-9), assert(X.under(n, M) <= M / (n + 1) + 1e-12);
    d = 1 / (2 - d);
  }
  let people = 0, left = 0;
  for (let s = 0; s < 150; s++) { const g = X.island(s); (people += sum(g[20])), (left += g[20].filter(Boolean).length); }
  near(people / 150 / 400, 1, 0.08), near(left / 150 / 400, 1 / 21, 0.004);
  for (let s = 7; s < 12; s++) { const g = X.island(s); console.log(s, [10, 30, 60].map((i) => `${sum(g[i])}/${g[i].filter(Boolean).length}/${Math.max(...g[i])}`).join(" ")); }
}
// any other rule with the mean 1
for (const p of [[0.5, 0, 0.5], [0.25, 0.5, 0.25], [0.9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0.1]]) { near(sum(p.map((v, k) => v * k)), 1); let d = 0; for (let i = 0; i < 20000; i++) d = p.reduceRight((s, v) => s * d + v, 0); assert(d > 0.999 && d < 1); }

// the largest of n
near(area((u) => Math.cos(u ** (1 / 400)), 0, 1), Math.cos(1), 0.01);
// misprints
{ const c = 3, n = 5000; let b = (1 - c / n) ** n, q = Math.exp(-c), t = 0; for (let k = 0; k < 60; k++) (t += Math.abs(b - q)), (b *= ((n - k) / (k + 1)) * (c / n / (1 - c / n))), (q *= c / (k + 1)); assert(t < 1e-3); }
// the account
for (const w of ["side", "up"]) for (const p of [1, 2, 3]) {
  const a = X.account(w, 6, p), z = X.account(w, 0.5, p);
  near(z.all, area((x) => (X.stay(x) + X.run(w, x, 0.5, p)) ** p, -9, 15), 1e-6), near(z.gone, area((x) => X.run(w, x, 0.5, p) ** p, -9, 15), 1e-6);
  near(a.all, a.kept + a.gone, 0.1), assert(p === 1 || z.all - z.kept - z.gone > 1);
  for (let s = 0; s <= 6; s += 0.1) assert(X.account(w, s, p).all < 7.5);
}

// birthdays
near(X.people(365), 24.6166, 1e-3), near(Math.sqrt((Math.PI * 365) / 2), 23.944, 1e-3);
for (const n of [1, 5, 50, 365]) near(area((x) => X.bare(n, x), 0, 60 * Math.sqrt(n) + 60, 200000), X.people(n), 1e-5);
for (let t = 0; t < 8; t += 0.1) for (let n = 1; n < 40; n++) { assert(X.glass(n + 1, t) <= X.glass(n, t) + 1e-12 && X.glass(n, t) >= Math.exp((-t * t) / 2) - 1e-12); assert(X.glass(n, -t) <= Math.exp((-t * t) / 2) + 1e-12); }
near(area((t) => (1 + t) * Math.exp(-t), 0, 60), 2, 1e-6), near(area((t) => Math.exp((-t * t) / 2), 0, 30), Math.sqrt(Math.PI / 2), 1e-9);
{ const n = 100; let f = 0; for (let k = 2; k <= n; k++) f += Math.log(k); near(Math.exp(f - n * Math.log(n) + n - Math.log(n) / 2), Math.sqrt(2 * Math.PI), 0.01); }

// the print
for (const n of [48, 96]) for (const [x, y] of [[0.3, 0.3], [0.6, 0.5], [0.8, 0.8]]) near(X.inFrame((a, b) => X.black(n, a, b), x, y, 0.3), X.inFrame(X.shade, x, y, 0.3), 0.02);
for (let i = 0; i < 100; i++) for (let j = 0; j < 100; j++) { const s = X.shade(i / 100, j / 100); assert(s > 0 && s < 1); }

// the walk
{
  const odd = (n) => Array.from({ length: n }, (_, i) => 1 / (2 * i + 3));
  for (let n = 0; n <= 6; n++) assert.equal(X.past(odd(n)), 0);
  assert(sum(odd(6)).toFixed(3) === "0.955");
  const q = X.past(odd(7)), exact = Number((10n ** 30n * 467807924713440738696537864469n) / 935615849440640907310521750000n) / 1e30;
  near(1 - 2 * q, 2 * exact, 1e-15), assert(q > 0 && q < 1e-11), assert.equal((1 - 2 * q).toFixed(13), "0.9999999999853");
  const e = sum(odd(7)) - 1; near((e ** 7 * 3 * 5 * 7 * 9 * 11 * 13 * 15) / (2 ** 7 * 5040) / q, 1, 1e-6);
  let s = 0, k = 1; while (s + 1 / (2 * k + 1) <= 2) s += 1 / (2 * k++ + 1); assert.equal(2 * k + 1, 113), assert.equal(k - 1, 55);
  const rnd = X.dice(3); // the same by throwing, for 1/2, 1/3, 1/4, 1/5
  const a = [1 / 2, 1 / 3, 1 / 4, 1 / 5]; let c = 0; for (let i = 0; i < 2e6; i++) if (1 + a.reduce((t, v) => t + v * (2 * rnd() - 1), 0) < 0) c++; near(c / 2e6, X.past(a), 2e-4);
  for (const r of Object.keys(X.rows)) for (let n = 0; n <= 9; n++) { const v = X.past(Array.from({ length: n }, (_, i) => X.rows[r].a(i + 1))); assert(v >= 0 && v < 0.5); }
  // the integral itself, with 1/2, 1/3, 1/4
  const b = a.slice(0, 3), sinc = (x) => (x ? Math.sin(x) / x : 1); near(area((x) => b.reduce((t, v) => t * sinc(v * x), sinc(x)), 0, 400, 400000), (Math.PI / 2) * (1 - 2 * X.past(b)), 1e-8);
}

// two rings
near(sum(X.ring.outer) / X.CELLS, 1 / 2), near(sum(X.ring.inner) / X.CELLS, 1 / 3), near(up(X.CELLS, (i) => X.meet(i)) / X.CELLS, 1 / 6), console.log("rings", Math.min(...Array.from({ length: 72 }, (_, i) => X.meet(i))), Math.max(...Array.from({ length: 72 }, (_, i) => X.meet(i))));

// the last problems
near(area((x) => (x ? x ** -x : 1), 0, 1, 200000), up(15, (n) => (n + 1) ** -(n + 1)), 1e-7), assert(up(15, (n) => (n + 1) ** -(n + 1)).toFixed(6) === "1.291286");
near(area((x) => (x ? (Math.exp(-x) - Math.exp(-2 * x)) / x : 1), 0, 60, 60000), Math.log(2), 1e-7);
