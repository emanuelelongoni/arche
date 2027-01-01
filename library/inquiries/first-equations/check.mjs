// Tests the mathematics of the pieces, and by numbers what the text says.
import * as X from "./math.js";
let bad = 0, seed = 7;
const ok = (what, yes) => yes || (bad++, console.log("WRONG:", what));
const near = (what, a, b, e = 1e-9) => ok(`${what}: ${a} for ${b}`, Math.abs(a - b) <= e);
const u = () => ((seed = (seed * 48271) % 2147483647) / 2147483647), { range } = X, PI = Math.PI;

// Beetles in regular polygons: simulate, compare with the formula
for (const n of [3, 4, 6, 7]) {
  let p = X.regular(n, 1); const h = 1e-5, N = Math.round(0.5 / h);
  for (let i = 0; i < N; i++) p = X.step(p, h);
  const side = Math.hypot(p[0][0] - p[1][0], p[0][1] - p[1][1]), q = X.regular(n, side);
  near(`side of ${n}`, side, X.sideAfter(n, 0.5), 1e-4);
  near(`place of ${n}`, Math.hypot(p[0][0] - q[0][0], p[0][1] - q[0][1]), 0, 1e-3);
}
near("square", 1 / X.loss(4), 1); near("hexagon", 1 / X.loss(6), 2); near("triangle", 1 / X.loss(3), 2 / 3);
near("one round", Math.exp(2 * PI), 535.5, 0.05); ok("under two millimetres", 1000 / Math.exp(2 * PI) < 2);
// Anywhere: the rate of the sum, and the time
for (let k = 0; k < 400; k++) {
  const n = 2 + Math.floor(u() * 9), p = range(n).map(() => [u(), u()]), h = 1e-7;
  ok("the sum falls fast enough", (X.perimeter(p) - X.perimeter(X.step(p, h))) / h >= X.loss(n) - 1e-3);
}
{ const H = X.hunt(X.crowd); ok("all meet in time", H.length < 39000 && H.length * 0.002 <= X.perimeter(X.crowd) / X.loss(10)); ok("they are together", X.perimeter(H.at(-1)) < 0.02); }
for (let n = 2; n < 60; n++) ok("fewer hunters are not slower", X.loss(n) >= X.loss(n + 1));

// Rope and pillar
near("one turn", Math.exp(0.3 * 2 * PI), 6.59, 0.005); near("three turns", X.pull(1, 0.3, 3), 286, 0.5); ok("28600", Math.round(X.pull(100, 0.3, 3) / 100) === 286); ok("nearly three tons", X.pull(100, 0.3, 3) / 9810 > 2.8 && X.pull(100, 0.3, 3) / 9810 < 3);
near("pillar", Math.log(2) / 0.0027, 257, 0.5); ok("ten kilometres", Math.abs(Math.exp(27) / 2 ** 39 - 1) < 0.05 && Math.abs(Math.exp(27) / 1e6 - 532048) < 1);

// The lake
near("passage .01", X.passage(0.01), 27.5, 0.05); near("passage .0025", X.passage(0.0025), 58.8, 0.06);
{ const s = X.stock(1, 0.26, 40), i = s.findIndex((x) => x <= 0); near("simulated", i * 0.02, X.passage(0.01), 0.03); }
for (const h of [0, 0.1, 0.2, 0.24]) { const [a, b] = X.rests(h); near("to the upper rest", X.stock(a + 0.02, h, 400).at(-1), b, 1e-6); if (a > 0.02) near("below it dies", X.stock(a - 0.01, h, 400).at(-1), 0); }
near("share .55", 0.55 * 0.45, 0.2475);

// Sharks
for (const e of [0, 0.2, 0.5]) for (const x0 of [0.4, 1.9, 3]) {
  const P = X.round(x0, e), s = X.sea(x0, 1 - e, e, P, 0.005);
  near("closed", Math.hypot(s.at(-1)[0] - x0, s.at(-1)[1] - 1 + e), 0, 0.02);
  near("kept", X.keeps(...s.at(-1), e), X.keeps(x0, 1 - e, e), 1e-7);
  near("mean fish", s.reduce((a, [x]) => a + x, 0) / s.length, 1 + e, 0.01); near("mean sharks", s.reduce((a, [, y]) => a + y, 0) / s.length, 1 - e, 0.01);
}
{ // crowding: H falls, with the rate of the text
  const k = 0.1, q = 1 - k, H = (x, y) => x - Math.log(x) + y - q * Math.log(y); let s = X.sea(2, 1, 0, 200, 0.01, k);
  for (let i = 1; i < 2000; i++) ok("H falls", H(...s[i]) <= H(...s[i - 1]) + 1e-12);
  near("rate of H", (H(...s[101]) - H(...s[99])) / 0.02, -k * (s[100][0] - 1) ** 2, 1e-4);
  near("ends at rest", Math.hypot(s.at(-1)[0] - 1, s.at(-1)[1] - q), 0, 1e-3);
}

// The ridge
ok("0.729 is too low", X.ridge(0.729, 9).way === -1); ok("0.72902 is too high", X.ridge(0.72902, 9).way === 1);
ok("14 digits: both neighbours leave on different sides", X.ridge(0.72901113294721, 11).way === -1 && X.ridge(0.72901113294723, 11).way === 1);
ok("0 falls, 1 climbs", X.ridge(0, 9).way === -1 && X.ridge(1, 9).way === 1);
near("creeps", X.ridge(0.3, 30).pts.at(-1)[1] + Math.sqrt(30), 0, 0.02);
for (const [k, t] of [[10, 6.7], [1000, 144]]) near("digits last", (0.75 * k * Math.log(10)) ** (2 / 3), t, 0.06);
near("a hundred times the digits", 100 ** (2 / 3), 21.5, 0.1);

// Wheels: the road lies at the depth of the touching point, the wheel rolls without slipping, corners stay above the road for 4 and more sides
for (const n of [4, 5, 6, 9]) for (let i = 0; i <= 400; i++) { const x = (i / 400) * 2 * X.half(n); for (const [a, b] of X.corners(n, x)) ok(`corner of ${n} above the road`, b <= X.road(n, a) + 1e-9); }
{ let hit = false; for (let i = 0; i <= 400; i++) for (const [a, b] of X.corners(3, (i / 400) * 2 * X.half(3))) hit ||= b > X.road(3, a) + 0.01; ok("a triangle gets stuck", hit); }
for (let i = 0; i < 50; i++) { const x = u() * X.half(4) * 0.99, th = X.turned(4, x); near("depth", 1 / Math.cos(th), Math.cosh(x), 1e-9); near("slope is length", Math.sinh(x), Math.tan(th), 1e-9); near("rolled", (X.turned(4, x + 1e-5) - th) / 1e-5, 1 / Math.cosh(x), 1e-4); }
near("clock", (1 / 16) ** 0.25, 0.5);

// Your turn
for (const p of range(19).map((i) => 0.06 + i * 0.01)) { const e = X.escape(p); ok(`duck ${p}`, e.safe === p > 1 - PI / 4); }
ok("too wide", !X.escape(0.26).opposite); ok("0.22", X.escape(0.22).safe && 1 / 0.22 - 4 > 0.5); near("fox", PI / 4, 0.785, 0.001); near("inner bound", 1 - PI / 4, 0.215, 0.001);
near("spared", X.spared(2), 0.203, 0.0005); near("peak", 1 - (1 + Math.log(2)) / 2, 0.153, 0.001);
{ let s = 0.99999, i = 0.00001, top = 0; for (let k = 0; k < 4e6 && i > 1e-9; k++) { const d = 2 * s * i * 1e-3; s -= d; i += d - i * 1e-3; top = Math.max(top, i); } near("simulated peak", top, 0.1534, 0.001); near("simulated end", s, 0.2032, 0.001); }
{ let x = 0, y = 100; for (let k = 0; k < 4e6; k++) { const r = Math.hypot(x, y); x += 1e-3 * (1 - x / r); y -= (1e-3 * y) / r; } near("the dog", x, 50, 0.01); }
near("snowball", 1 / (1 - 0.5 ** (1 / 3)), 4.85, 0.005); near("radius", 1 - 0.5 ** (1 / 3), 0.2063, 1e-4);

console.log(bad ? `${bad} wrong` : "the numbers hold");
process.exit(bad ? 1 : 0);
