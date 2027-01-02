// Tests the mathematics of the pieces, and by numbers what the text says.
import * as X from "./math.js";
let bad = 0, seed = 7;
const ok = (what, yes) => yes || (bad++, console.log("WRONG:", what));
const near = (what, a, b, e = 1e-9) => ok(`${what}: ${a} for ${b}`, Math.abs(a - b) <= e);
const u = () => ((seed = (seed * 48271) % 2147483647) / 2147483647), { range, TAU } = X, PI = Math.PI;
const mean = (f, a, b, n) => range(n).reduce((s, i) => s + f(a + ((b - a) * (i + 0.5)) / n), 0) / n;
const list = (a) => X.distances(a).join();

// Rulers
ok("first ruler", list([0, 2, 7, 10]) === "2,3,5,7,8,10");
{ let found = []; for (let a = 1; a < 10; a++) for (let b = a + 1; b < 10; b++) if (list([0, a, b, 10]) === "2,3,5,7,8,10") found.push([a, b].join()); ok("only these two", found.join(" ") === "2,7 3,8"); }
ok("twins", list(X.TWINS[0]) === list(X.TWINS[1]) && list(X.TWINS[0]) === [...range(13).map((i) => i + 1), 16, 17].join());
ok("turned round", X.TWINS[0].map((a) => 17 - a).reverse().join() === "0,5,7,13,16,17");
{ const U = [6, 7, 9], V = [-6, 2, 6], a = U.flatMap((x) => V.map((y) => x + y)).sort((p, q) => p - q), b = U.flatMap((x) => V.map((y) => x - y)).sort((p, q) => p - q); ok("sums and differences", a.join() === "0,1,3,8,9,11,12,13,15" && b.join() === "0,1,3,4,5,7,12,13,15" && list(a) === list(b) && X.distances(a).length === 36); }
for (let i = 0; i < 50; i++) { const q = 3 * u(); near("equal strengths", X.strength(X.TWINS[0], q), X.strength(X.TWINS[1], q), 1e-9); near("from distances", X.strength(X.TWINS[0], q), 6 + X.distances(X.TWINS[0]).reduce((s, d) => s + 2 * Math.cos(TAU * d * q), 0), 1e-9); }
near("listen", mean((q) => X.strength(X.TWINS[0], q) * Math.cos(TAU * 7 * q), 0, 50, 40000), 1, 1e-6); near("listen to 14", mean((q) => X.strength(X.TWINS[0], q) * Math.cos(TAU * 14 * q), 0, 50, 40000), 0, 1e-6);
// Light
for (const q of [0.3, 1.7]) near("slit", mean((x) => Math.cos(TAU * x * q), -0.4, 0.4, 20000) * 0.8, Math.sin(PI * 0.8 * q) / (PI * q), 1e-7);
near("hair in mm", (2 * 650e-9) / 0.016, 8.1e-5, 1e-6);
near("two slits", X.slits(2, 0.1, 0.3, 1.1), Math.cos(PI * 0.3 * 1.1) ** 2 * X.S(0.11) ** 2, 1e-12);
near("dark at 1.3 cm", X.slits(1, 0.1, 0.3, 13 / 1.3), 0, 1e-12);
{ const N = 1000, s = 2; near("first zero", X.strength(range(N).map((k) => k * s), 1 / s + 1 / (N * s)), 0, 1e-6); near("24 degrees", (Math.asin(0.65 / 1.6) * 180) / PI, 24, 0.1); }
{ let c = 0; const N = 200000; for (let i = 0; i < N; i++) c += Math.cos(TAU * 2 * (0.4 * u() - 0.2)); near("trembling", c / N, X.S(0.8), 5e-3); }
// Shadows
for (const n of [2, 3, 4, 5, 7]) {
  const p = X.corners(n), full = p.filter((_, i) => i % 2 === 0), hollow = p.filter((_, i) => i % 2); let equal = 0;
  for (let k = 0; k < 720 * n; k++) if (X.same(X.shadow(full, (k * PI) / (720 * n)), X.shadow(hollow, (k * PI) / (720 * n)))) equal++;
  ok(`n directions for ${n}: ${equal}`, equal === n);
}
{ const V = [[1, 0], [0.5, 1], [-1, 2]], pts = range(8).map((m) => [0, 1].map((j) => V.reduce((s, v, i) => s + ((m >> i) & 1) * v[j], 0))), w = range(8).map((m) => (-1) ** ((m & 1) + ((m >> 1) & 1) + ((m >> 2) & 1)));
  for (const v of V) pts.forEach((p) => near("ghost", pts.reduce((s, q, i) => s + (Math.abs((q[0] - p[0]) * v[1] - (q[1] - p[1]) * v[0]) < 1e-9 ? w[i] : 0), 0), 0)); }
// Voices and pulses
near("carry", 2 * Math.cos(1.3) ** 2, 1 + Math.cos(2.6)); near("pulse", mean((q) => Math.cos(TAU * 2.3 * q), -0.5, 0.5, 20000), X.S(2.3), 1e-7); ok("six voices", (108 - 60) / 8 === 6);
// The golden row
for (let a = -40; a <= 40; a += 1) for (let b = -40; b <= 40; b += 1) ok(`missing spot ${a} ${b}`, (X.spot(a, b)[1] < 1e-12) === (b === 2 * a && a !== 0));
ok("steps", range(13).map((n) => (X.golden(n + 1) - X.golden(n) > 1.5 ? "L" : "S")).join("") === "SLSLLSLSLLSLL");
for (const [a, b] of [[1, 1], [2, 1], [3, 2], [5, 3], [1, 0], [4, 1]]) { const [q, s] = X.spot(a, b), N = 60000, x = range(N).map(X.golden); near(`spot ${a} ${b}`, X.strength(x, q) / N ** 2, s, 2e-3); }
[[1, 1, 1.17], [2, 1, 1.89], [3, 2, 3.07], [5, 3, 4.96]].forEach(([a, b, q]) => near("place", X.spot(a, b)[0], q, 0.006));
{ const N = 60000, x = range(N).map(X.golden); for (const q of [0.5, 1.3, PI]) ok(`dark at ${q}`, X.strength(x, q) / N ** 2 < 2e-3); }
// Darts
const ms = [3, 5, 7, 9, 11, 13, 15];
near("0.955", X.reach(ms.slice(0, 6)), 0.955, 5e-4); near("1.022", X.reach(ms), 1.022, 5e-4); ok("digits", X.inside(ms).toFixed(14) === "0.99999999998529");
for (const k of [1, 2, 4]) near("integral 1", 2 * 400 * mean((x) => ms.slice(0, k).reduce((p, m) => p * X.S(x / m), X.S(x)), 0, 400, 400000), 1, 3e-3);
{ const f = X.darts(ms.slice(0, 3)); near("whole", f.reduce((s, [, v]) => s + v, 0) * (2 / 2400), 1, 4e-3); near("top", Math.max(...f.map((p) => p[1])), 3, 1e-2); }
// Antennas
ok("four", list([0, 1, 4, 6]) === "1,2,3,4,5,6"); near("at 3/42", 4 + Math.sin((21 * PI) / 14) / Math.sin(PI / 14), 4 - 4.494, 1e-3);
for (let n = 5; n < 200; n++) { const m = n * n - n + 1; ok("negative", n - 1 - 1 / Math.sin((3 * PI) / (2 * m)) < 0); }
// Two houses
for (const d of [1, 2, 0.25, 0.75, 1.25, 3.75]) near("perpendicular", 2 * Math.abs(Math.cos(TAU * d) * X.S(d)), 0, 1e-9);
if (bad) throw new Error(`${bad} wrong in fourier-transform`);
console.log("fourier-transform: the numbers hold");
