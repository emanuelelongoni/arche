// Tests the mathematics of the pieces, and by numbers what the text says.
import * as X from "./math.js";
let bad = 0, seed = 7;
const ok = (what, yes) => yes || (bad++, console.log("WRONG:", what));
const near = (what, a, b, e = 1e-9) => ok(`${what}: ${a} for ${b}`, Math.abs(a - b) <= e);
const u = () => ((seed = (seed * 48271) % 2147483647) / 2147483647), { range } = X;

// The river and the rain
near("he has the hat", X.boat(0.5), X.hat(0.5));
near("two kilometres", X.hat(0.5), 2);
const water = (A, B, D, w, s, v) => (A * Math.abs(v - s) * D) / v + (B * w * D) / v;
for (let i = 0; i < 300; i++) {
  const [A, B, D, w, s] = range(5).map(() => 0.2 + u()), vs = range(4000).map((k) => (k + 1) / 200), best = Math.min(...vs.map((v) => water(A, B, D, w, s, v)));
  if (A * s > B * w) ok("best is the wind", water(A, B, D, w, s, s) <= best + 1e-9);
  else ok("best is as fast as possible", water(A, B, D, w, s, 20) <= best + 1e-9);
}
// Four walkers
for (const n of "ABC") for (const m of "ABC") if (n < m) { const [a, b] = X.crossing(X.walkers(0, 1)[n], X.walkers(0, 1)[m]); near(`${n} meets ${m}`, a, b); }
let hits = [];
for (let k = -10; k <= 15; k++) for (let q = 10; q <= 30; q++) {
  const W = X.walkers(k / 10, q / 20), e = [..."ABC"].map((n) => { const [a, b] = X.crossing(W.D, W[n]); return Math.abs(a - b) < 0.005; });
  if (e[0] && e[1]) hits.push([k, q]), ok("then C", e[2]);
}
ok("exactly one way for D", hits.length === 1 && hits[0][0] === 0 && hits[0][1] === 20);
{
  const p = Object.values(X.walkers(0, 1)).map((w) => X.at(w, 0)); // no three through one point
  const cr = []; const W = Object.values(X.walkers(0, 1));
  for (let i = 0; i < 4; i++) for (let j = 0; j < i; j++) cr.push(X.at(W[i], X.crossing(W[i], W[j])[0]));
  for (let i = 0; i < 6; i++) for (let j = 0; j < i; j++) ok("crossings differ", Math.hypot(cr[i][0] - cr[j][0], cr[i][1] - cr[j][1]) > 1);
}
// 17 checks: rank of all 45 equations for ten random roads
{
  const n = 10, P = range(n).map(() => [u(), u(), u() * 6]), rows = [];
  for (let i = 0; i < n; i++) for (let j = 0; j < i; j++) {
    const v = [Math.cos(P[i][2]), Math.sin(P[i][2])], w = [Math.cos(P[j][2]), Math.sin(P[j][2])], [a, b] = X.crossing([P[i], v], [P[j], w]), r = Array(2 * n).fill(0);
    r[2 * i] = 1; r[2 * i + 1] = a; r[2 * j] = -1; r[2 * j + 1] = -b; rows.push(r);
  }
  let rank = 0;
  for (let c = 0; c < 2 * n; c++) {
    let p = rank; for (let i = rank; i < rows.length; i++) if (Math.abs(rows[i][c]) > Math.abs(rows[p][c])) p = i;
    if (rank >= rows.length || Math.abs(rows[p][c]) < 1e-7) continue;
    [rows[p], rows[rank]] = [rows[rank], rows[p]];
    for (let i = rank + 1; i < rows.length; i++) { const f = rows[i][c] / rows[rank][c]; for (let k = c; k < 2 * n; k++) rows[i][k] -= f * rows[rank][k]; }
    rank++;
  }
  ok(`rank 17, found ${rank}`, rank === 17);
}
// Ants: simulated with real turning round, in half steps, against the order of the points
for (let k = 0; k < 200; k++) {
  const n = 2 + Math.floor(6 * u()), L = 40, ants = [...new Set(range(n).map(() => 2 * Math.floor(20 * u())))].sort((a, b) => a - b).map((a) => [a, u() < 0.5 ? 1 : -1]), m = ants.length, start = ants.map((a) => [...a]);
  // ring of length L, step 1, they meet at whole numbers because all places are even
  let pos = ants.map(([a]) => a), dir = ants.map(([, d]) => d);
  for (let t = 0; t < L; t++) {
    pos = pos.map((x, i) => x + dir[i]);
    const here = new Map(); pos.forEach((x, i) => { const y = ((x % L) + L) % L; here.set(y, [...(here.get(y) || []), i]); });
    for (const g of here.values()) if (g.length === 2) g.forEach((i) => (dir[i] = -dir[i]));
  }
  const s = start.reduce((a, [, d]) => a + d, 0);
  start.forEach((_, i) => { const j = (((i + s) % m) + m) % m; ok("ring", ((pos[i] % L) + L) % L === start[j][0] && dir[i] === start[j][1]); });
}
// Three balls: count by simulation
for (let k = 0; k < 400; k++) {
  const m = range(3).map(() => 10 ** (2 * u() - 1)), top = Math.ceil(Math.PI / X.angle(...m) - 1e-9);
  const x = [0, u(), 1], v = range(3).map(() => 2 * u() - 1), run = (sg) => {
    let y = [...x], w = v.map((a) => sg * a), c = 0;
    for (; c < 500; c++) {
      const t = [0, 1].map((i) => (w[i] > w[i + 1] + 1e-13 ? (y[i + 1] - y[i]) / (w[i] - w[i + 1]) : Infinity)), i = t[0] < t[1] ? 0 : 1;
      if (t[i] === Infinity) break;
      y = y.map((a, j) => a + w[j] * t[i]);
      const q = (m[i] * w[i] + m[i + 1] * w[i + 1]) / (m[i] + m[i + 1]);
      w[i] = 2 * q - w[i]; w[i + 1] = 2 * q - w[i + 1]; y[i] = y[i + 1];
    }
    return c;
  };
  const c = run(1) + run(-1);
  ok(`at most ${top}, found ${c}`, c <= top && c >= top - 1);
}
near("60 degrees", X.angle(1, 1, 1), Math.PI / 3);
near("8.1 degrees", (X.angle(100, 1, 100) * 180) / Math.PI, 8.07, 0.01);
ok("23", Math.ceil(Math.PI / X.angle(100, 1, 100)) === 23);
for (const m of [1, 0.3, 0.01]) for (const th of [0, 0.4, 1]) {
  const a = X.angle(1, m, 1), b = X.balls(m, 1, th * a);
  near("middle of mass", b[0] + m * b[1] + b[2], 0); near("size", b[0] ** 2 + m * b[1] ** 2 + b[2] ** 2, 1);
  ok("order", b[0] <= b[1] + 1e-9 && b[1] <= b[2] + 1e-9);
  if (th === 0) near("wall 1", b[0], b[1]); if (th === 1) near("wall 2", b[1], b[2], 1e-7);
}
// The cradle
for (const p of [[0, 0, 1], [-1 / 3, 2 / 3, 2 / 3]]) near("sum", p[0] + p[1] + p[2], 1), near("squares", p.reduce((s, v) => s + v * v, 0), 1);
// The lever, pushes
const rows = [...[-2.5, -1.5, -0.5, 0.5, 1.5, 2.5], ...[3.5, 4.5, 5.5, 6.5]];
near("middle", rows.reduce((a, b) => a + b) / 10, 2);
ok("one metre apart", rows.every((v, i) => !i || Math.abs(v - rows[i - 1] - 1) < 1e-12));
// Rowers
near("1.160", 368.5 / 317.75, 1.16, 5e-4); near("0.107", Math.log(368.5 / 317.75) / Math.log(4), 0.107, 5e-4); near("0.099", Math.log(390.74 / 317.75) / Math.log(8), 0.099, 6e-4); near("1.167", 4 ** (1 / 9), 1.167, 5e-4); near("1.08", 2 ** (1 / 9), 1.08, 1e-3);
{ const best = range(61).map((i) => i / 200).reduce((a, b) => (X.crewLine(a).miss <= X.crewLine(b).miss ? a : b)); near("best exponent on the slider", best, 0.105, 0.0051); }
near("0.71", Math.SQRT1_2, 0.71, 0.005); near("0.41", Math.sqrt(1 / 6), 0.41, 0.005);
// Velocities
for (let k = 0; k < 200; k++) {
  const K = 2 * u() - 1, v = u() - 0.5, w = u() - 0.5, M = (v) => { const g = 1 / Math.sqrt(1 - K * v * v); return [[g, -g * v], [-g * K * v, g]]; };
  const A = M(v), B = M(w), C = range(2).map((i) => range(2).map((j) => B[i][0] * A[0][j] + B[i][1] * A[1][j])), D = M(X.plus(v, w, K));
  C.flat().forEach((c, i) => near("again a change", c, D.flat()[i], 1e-9));
}
near("2 and 2", X.plus(2, 2, -1), -4 / 3); ok("1 and 1", Number.isNaN(X.plus(1, 1, -1)));
near("298 000", 225000 / Math.sqrt(0.57), 298000, 100); near("hat", (1.1 * 2.2) / 9e16, 1e-17, 2e-17);
// Your turn
near("messenger", 1 / Math.SQRT2 + 1 / (2 + Math.SQRT2), 1); near("goose", 2 ** (2 / 3), 1.59, 5e-3);
for (const n of [2, 3, 5]) { // balls and a wall
  const a = range(n).map((i) => 1 + i + 0.3 * u()), s = range(n).map((i) => (1 + i) ** 1.5 + 0.1 * u());
  let c = n; for (let i = 0; i < n; i++) for (let j = 0; j < i; j++) c += [(a[i] - a[j]) / (s[i] - s[j]), (a[i] + a[j]) / (s[i] + s[j])].filter((t) => t > 0).length;
  ok("n squared", c === n * n);
}
if (bad) throw new Error(`${bad} wrong in before-forces`);
console.log("before-forces: the numbers hold");
