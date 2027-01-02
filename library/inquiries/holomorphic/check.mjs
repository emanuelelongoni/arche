// By numbers: what the pieces and the text say.
import assert from "node:assert/strict";
import * as X from "./math.js";
const { add, sub, mul, conj, size } = X.C, near = (a, b, e = 1e-9) => assert(Math.abs(a - b) < e, `${a} is not ${b}`), nearC = (a, b, e = 1e-9) => assert(size(sub(a, b)) < e, `${a} is not ${b}`);
const rnd = (() => { let s = 4711; return (a = 0, b = 1) => ((s = (s * 48271) % 2147483647), a + ((b - a) * s) / 2147483647); })(), z = (r = 2) => [rnd(-r, r), rnd(-r, r)];
const i = [0, 1], pow = (w, n) => { let p = [1, 0]; for (let k = 0; k < n; k++) p = mul(p, w); return p; };
const around = (f, c, r, n = 4096) => { let s = [0, 0]; for (let k = 0; k < n; k++) { const t = (2 * Math.PI * k) / n, u = [Math.cos(t), Math.sin(t)], w = add(c, mul([r, 0], u)); s = add(s, mul(f(w), mul(i, mul([r * 2 * Math.PI / n, 0], u)))); } return s; };

// the net
for (let t = 0; t < 50; t++) { const a = z(), b = z(), d = z(), c = X.fourth(a, b, d); nearC(sub(d, b), mul(i, sub(c, a))), nearC(X.walk((p) => ({ "0,0": a, "1,0": b, "1,1": c, "0,1": d })[p.join()], [[0, 0], [1, 0], [1, 1], [0, 1]]), [0, 0]); }
{
  const zero = [0, 0], e = [1, 0], F = X.fill([e, zero, zero, zero, zero], [e, zero, zero, zero, zero]);
  nearC(F[1][1], [1, 0]), nearC(F[2][1], [0, -1]), nearC(F[1][2], [0, 1]), nearC(F[2][2], [3, 0]), nearC(F[3][3], [13, 0]), nearC(F[4][4], [63, 0]);
  const low = [0, 1, 2, 3].map((j) => pow([j, 0], 2)), left = [0, 1, 2, 3].map((k) => pow([0, k], 2)), G = X.fill(low, left);
  for (let j = 0; j < 4; j++) for (let k = 0; k < 4; k++) nearC(G[j][k], pow([j, k], 2));
  for (let t = 0; t < 20; t++) { const w = z(), h = rnd(0.1, 1), f = (p) => pow(p, 3), s = (p) => add(w, mul([h, 0], p)); nearC(sub(sub(f(s(i)), f(s([1, 0]))), mul(i, sub(f(s([1, 1])), f(w)))), [h ** 3, h ** 3]); }
}
// costs
for (let x = 0; x < 6; x++) for (let y = 0; y < 4; y++) nearC(X.mesh(X.fields.mirror.f, x, y), [0, 2]), nearC(X.mesh(X.fields.square.f, x, y), [0, 0]), nearC(X.mesh(X.fields.cube.f, x, y), [0, -1]);
for (let t = 0; t < 60; t++) { const land = new Set(); for (let x = 0; x < 6; x++) for (let y = 0; y < 4; y++) if (rnd() < 0.5) land.add(`${x},${y}`); for (const { f } of Object.values(X.fields)) nearC(X.around(f, land), [...land].reduce((s, m) => add(s, X.mesh(f, ...m.split(",").map(Number))), [0, 0]), 1e-8); }
{ const b = 0.7; let s = 0; for (let x = -9; x < 9; x += 0.001) s += Math.exp(-x * x) * Math.cos(2 * b * x) * 0.001; near(s, Math.sqrt(Math.PI) * Math.exp(-b * b), 1e-6); }

// Cauchy's formula for a rational function, and the coefficients
{ const f = (w) => X.div([1, 0], sub([2, 1], w)); for (let t = 0; t < 20; t++) { const p = z(0.9); nearC(around((w) => X.div(f(w), sub(w, p)), [0, 0], 1.5), mul([0, 2 * Math.PI], f(p)), 1e-7); } }
// the step to the side
{ const c = X.curves; for (const k of Object.keys(c)) { assert(X.right(X.aside(c[k], 1e-8), c[k].slope) >= 14), assert(X.right(X.aside(c[k], 1e-20), c[k].slope) >= 14), assert(X.right(X.usual(c[k], 1e-15), c[k].slope) <= 3), near(X.aside(c[k], 1e-100), c[k].slope, 1e-15), assert.equal(X.usual(c[k], 1e-17), 0); } near((X.aside(c.exp, 0.01) - Math.E) / (-(1e-4) / 6), Math.E, 1e-3); }

// rooms
for (const t of [0.3, 1, 2, 2.9]) { const on = (c, r) => X.div([1, 0], add([c, 0], mul([r, 0], [Math.cos(t), Math.sin(t)])))[0]; near(on(1, 1), 0.5), near(on(0.5, 0.5), 1); }
near(X.steep(2 * Math.PI, 0.01) / X.steep(2 * Math.PI, 1), 10), near(X.steep(Math.PI, 0.01), 1);
for (const b of [1, 2, 4, 6]) for (const t of [0.2, 0.5, 0.8]) { const r = X.level(0.4, b, t * b), k = Math.PI / b; near(r ** k * Math.sin(k * t * b), 0.4); }

// the river
for (const t of [0.1, 1, 2, 3]) { const p = [Math.cos(t), Math.sin(t)]; near(X.river(p)[1], 0), assert(X.speed(p) <= 2 + 1e-12); }
near(X.speed([0, 1]), 2), near(X.speed([-1, 0]), 0);
for (const c of [0.27, 1, 2]) for (const x of [-3, -0.5, 0, 0.9, 2]) near(X.river([x, X.stream(c, x)])[1], c, 1e-9);
// rabbits
{ const g = (1 + Math.sqrt(5)) / 2; let a = 0, b = 1; for (let n = 0; n < 30; n++) { near((g ** n - Math.cos(Math.PI * n) * g ** -n) / Math.sqrt(5), a, 1e-6); if (n > 0) assert(a + 2 * b >= 2 * a); [a, b] = [b, a + b]; } }

// whole values
{
  const binom = (n, k) => { let b = 1; for (let j = 1; j <= k; j++) b = (b * (n - k + j)) / j; return b; };
  for (let n = 1; n < 9; n++) {
    const d = (f) => Array.from({ length: n + 1 }, (_, k) => (-1) ** (n - k) * binom(n, k) * f(k)).reduce((a, b) => a + b, 0);
    near(d((k) => 2 ** k), 1), near(d((k) => k * k), n === 1 ? 1 : n === 2 ? 2 : 0);
    const fact = Array.from({ length: n }, (_, k) => k + 1).reduce((a, b) => a * b, 1), two = ([x, y]) => [2 ** x * Math.cos(y * Math.LN2), 2 ** x * Math.sin(y * Math.LN2)];
    nearC(around((w) => { let q = [1, 0]; for (let k = 0; k <= n; k++) q = mul(q, sub(w, [k, 0])); return X.div(mul([fact, 0], two(w)), q); }, [0, 0], 2 * n), [0, 2 * Math.PI], 1e-6);
    near(X.bound(0.5, n), Math.log((2 * Math.exp(n)) / binom(2 * n, n))), assert(binom(2 * n, n) >= 4 ** n / (2 * n + 1));
  }
  for (let a = 0.1; a < 0.66; a += 0.01) assert(X.settled(a, 200) > 0, a);
  for (let a = 0.7; a <= 1; a += 0.01) for (let n = 1; n <= 200; n++) assert(X.bound(a, n) > 0);
}
// the edge
for (let k = 1; k <= 11; k++) { const r = 1 - 2 ** -k; assert(X.spikes(r, 0) > k - 1 && X.spikes(r, 0) < 12), assert(X.spikes(r, 1 / 8) >= X.spikes(r ** 8, 0) - 3); }
// the mirror
near(X.fit(0, 5).error, 1);
{ const t = Date.now(); console.log([15, 30, 45, 90, 180].map((g) => [3, 6, 12, 24].map((d) => X.fit((g * Math.PI) / 180, d).error.toFixed(3)).join(" ")).join(" | "), (Date.now() - t) / 20, "ms each"); }
for (const g of [0.5, 1, 2, 3]) { let last = 1; for (const d of [2, 5, 9, 14, 20]) { const e = X.fit(g, d).error; assert(e <= last + 0.01, `${g} ${d} ${e} ${last}`); last = e; } }
assert(X.fit(Math.PI, 24).error < 1e-3);
assert(2 ** 29 < 1e9 && 2 ** 30 > 1e9), near(1e-9 * 1.8 ** 29, 0.025, 5e-4);
