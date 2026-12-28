// Tests the numbers that the text of "Quick here, strong there" states.
import assert from "node:assert/strict";
import * as X from "./math.js";
const near = (a, b, e = 1e-9) => assert(Math.abs(a - b) < e, `${a} is not ${b}`);
let seed = 7; const rnd = () => (seed = (seed * 48271) % 2147483647) / 2147483647, r = () => 4 * rnd() - 2;
const mul = (A, B) => A.map((q) => B[0].map((_, j) => q.reduce((a, x, k) => a + x * B[k][j], 0)));
const tr = (A) => A[0].map((_, j) => A.map((q) => q[j]));
/** The half axes found by going round the circle. */
const byHand = ([a, b, c, d]) => { const l = Array.from({ length: 20000 }, (_, i) => { const t = (i * Math.PI) / 20000, [x, y] = [Math.cos(t), Math.sin(t)]; return Math.hypot(a * x + b * y, c * x + d * y); }); return [Math.max(...l), Math.min(...l)]; };

// The arm
for (const [deg, s1, s2] of [[45, 1, 1], [180, Math.sqrt(1 + (1 + Math.SQRT2) ** 2), 0], [0, Math.sqrt(1 + (Math.SQRT2 - 1) ** 2), 0]]) { const a = X.arm(X.rad(deg)); near(a.s[0], s1, 1e-7), near(a.s[1], s2, 1e-7); }
for (let d = 0; d <= 180; d += 5) { const a = X.arm(X.rad(d)); near(a.s[0] * a.s[1], Math.SQRT2 * Math.sin(X.rad(d)), 1e-9); if (d !== 45) assert(a.s[0] - a.s[1] > 0.03); }

// Two wheels, and the formula with S and D
for (let i = 0; i < 25; i++) {
  const m = [r(), r(), r(), r()], [a, b, c, d] = m, { s, tilt } = X.axes(...m), h = byHand(m); near(s[0], h[0], 1e-6), near(s[1], h[1], 1e-3);
  const p = [(a + d) / 2, (c - b) / 2], q = [(a - d) / 2, (c + b) / 2]; near(Math.hypot(...p) + Math.hypot(...q), s[0]), near(Math.abs(Math.hypot(...p) - Math.hypot(...q)), s[1], 1e-7);
  const u = [Math.cos(tilt), Math.sin(tilt)]; near(Math.hypot(a * u[0] + c * u[1], b * u[0] + d * u[1]), s[0]); // forces: the size of A^T u is s_1
}
assert(X.hit(3.5, 1.5, X.rad(70)) && X.hit(1.5, 3.5, X.rad(70)) && !X.hit(4, 1, 0));
for (let i = 0; i < 40; i++) { const [x, y] = X.pen(3.5, 1.5, X.rad(70), i), c = Math.cos(-X.goal.tilt), s = Math.sin(-X.goal.tilt); near(((c * x - s * y) / 5) ** 2 + ((s * x + c * y) / 2) ** 2, 1); }

// Towers
for (let i = 0; i < 200; i++) {
  const ship = [700 * rnd(), 450 * rnd()], [t1, t2] = X.towers, u = (t) => Math.atan2(ship[1] - t[1], ship[0] - t[0]), th = u(t1) - u(t2), e = X.errors(ship, 2);
  near(e.s[0] ** 2, 1 + Math.abs(Math.cos(th))), near(e.s[1] ** 2, 1 - Math.abs(Math.cos(th)));
  assert(1 / X.errors(ship, 2).s[1] >= 1 - 1e-9 && 1 / X.errors(ship, 3).s[1] >= Math.sqrt(2 / 3) - 1e-9);
}
near(1 / X.errors([350, 240], 2).s[1], 1); // on the circle over the two towers
let low = 9, where; for (let x = 0; x <= 700; x += 2) for (let y = 0; y <= 450; y += 2) { const v = 1 / X.errors([x, y], 3).s[1]; if (v < low) (low = v), (where = [x, y]); }
near(low, Math.sqrt(2 / 3), 1e-3); console.log("three towers: best near", where);

// Laying on each other
const M = X.table(), fit = X.axes(...M), D = M[0] * M[3] - M[1] * M[2], size = [...X.first, ...X.second].reduce((a, p) => a + p[0] ** 2 + p[1] ** 2, 0);
const least = (over) => Math.min(...Array.from({ length: 3600 }, (_, i) => X.misfit((i * Math.PI) / 1800, over)));
assert(D < 0); near(least(true), size - 2 * (fit.s[0] + fit.s[1]), 1e-3), near(least(false), size - 2 * (fit.s[0] - fit.s[1]), 1e-3);
console.log("match: ", least(true).toFixed(3), least(false).toFixed(3));

// The pond
for (const c of [1, 4]) X.pond(c, 30).forEach(([x], n) => near(x, 10 * c * (0.9 ** n - 0.8 ** n)));
const p4 = X.pond(4, 40).map((q) => q[0]); assert.equal(p4.indexOf(Math.max(...p4)), 6), near(Math.max(...p4), 10.77, 0.01);
assert((9 / 8) ** 5 < 2 && (9 / 8) ** 6 > 2);
const A = X.axes(0.9, 4, 0, 0.8); near(A.s[0], 4.17, 0.005), near(A.s[0] ** 2, 17.4, 0.05), near(Math.sqrt(18.89), 4.346, 1e-3), near(Math.sqrt(16.01), 4.001, 1e-3);
const l = X.axes(0.9 ** 400, 40 * (0.9 ** 400 - 0.8 ** 400), 0, 0.8 ** 400).s[0] ** (1 / 400); near(l, 0.9, 0.01);

// Signs
X.signs.forEach((a, i) => X.signs.forEach((b, j) => i !== j && assert.equal(a.reduce((s, x, k) => s + x * b[k], 0), 0)));
let top = 0; const pick = (m) => [...Array(8).keys()].filter((i) => (m >> i) & 1);
for (let m = 1; m < 256; m++) { const R = pick(m), h = X.signs[0].map((_, j) => R.reduce((a, i) => a + X.signs[i][j], 0)); for (const sg of [1, -1]) { let s = 0; h.map((v) => v * sg).sort((a, b) => b - a).forEach((v, b) => { s += v; top = Math.max(top, s); assert(s <= Math.sqrt(8 * R.length * (b + 1)) + 1e-9); }); } }
console.log("corner: the farthest is", top, "; at the start", X.part([0, 1, 2], [0, 1, 2]));
for (const q of [2, 3, 5]) {
  const P = []; for (let a = 0; a < q; a++) { for (let b = 0; b < q; b++) P.push([1, a, b]); P.push([0, 1, a]); } P.push([0, 0, 1]); assert.equal(P.length, q * q + q + 1);
  const on = P.map((x) => P.map((y) => ((x[0] * y[0] + x[1] * y[1] + x[2] * y[2]) % q === 0 ? 1 : 0)));
  for (let k = 0; k < 100; k++) { const a = P.map(() => rnd() < 0.4), b = P.map(() => rnd() < 0.4), na = a.filter(Boolean).length, nb = b.filter(Boolean).length; let c = 0; on.forEach((z, i) => z.forEach((v, j) => (c += v && a[i] && b[j] ? 1 : 0))); assert(Math.abs(c - ((q + 1) * na * nb) / P.length) <= Math.sqrt(q * na * nb) + 1e-9); }
}
near((32 / 993) * 173 ** 2, 964.5, 0.05), near(Math.sqrt(31) * 173, 963.2, 0.05), assert.equal(31 * 31 + 32, 993);

// Arrows
let most = -9; for (let m = 0; m < 16; m++) { const [a, b, c, d] = [0, 1, 2, 3].map((i) => ((m >> i) & 1 ? 1 : -1)); most = Math.max(most, a * c + a * d + b * c - b * d); } assert.equal(most, 2);
near(X.total([0, Math.PI / 2, Math.PI / 4, -Math.PI / 4]), 2 * Math.SQRT2); for (let i = 0; i < 5000; i++) assert(X.total([0, 0, 0, 0].map(() => 7 * rnd())) <= 2 * Math.SQRT2 + 1e-9);
assert((4 + 2 * Math.SQRT2) / 8 > 0.85 && Math.PI / 2 / Math.log(1 + Math.SQRT2) < 1.783);
for (let k = 0; k < 20; k++) { const B = [0, 1, 2].map(() => [r(), r(), r(), r()]), S = B.flat().reduce((a, x) => a + x * x, 0); let v = 0; for (let m = 0; m < 16; m++) { const e = [0, 1, 2, 3].map((i) => ((m >> i) & 1 ? 1 : -1)); v = Math.max(v, Math.hypot(...B.map((q) => q.reduce((a, x, i) => a + x * e[i], 0)))); } assert(v >= Math.sqrt(S) - 1e-9); }

// Four problems
let Y = [[2, 1], [0.3, -1]]; const [B, start] = [Y, X.axes(...Y.flat())];
for (let i = 0; i < 12; i++) { const [[a, b], [c, d]] = Y, D = a * d - b * c; Y = [[(a + d / D) / 2, (b - c / D) / 2], [(c - b / D) / 2, (d + a / D) / 2]]; }
const I = mul(tr(Y), Y); near(I[0][0], 1), near(I[0][1], 0), near(I[1][1], 1);
near(B.flat().reduce((a, x, i) => a + (x - Y.flat()[i]) ** 2, 0), start.s.reduce((a, s) => a + (s - 1) ** 2, 0));
near(1 / Math.cos(X.rad(80)) ** 2, 33, 0.3), near(30.37 / 2.166, 14, 0.1); // areas of Africa and Greenland in millions of square kilometres
console.log("svd: all numbers agree");
