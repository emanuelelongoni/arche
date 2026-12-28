// Tests the mathematics of the pieces, and by numbers what the text says.
import * as X from "./math.js";
let bad = 0, done = 0;
const ok = (what, yes) => (done++, yes || (bad++, console.log("WRONG:", what)));
const near = (what, a, b, e = 1e-9) => ok(`${what}: ${a} for ${b}`, Math.abs(a - b) <= e);
const same = (what, a, b, e = 1e-9) => (ok(`${what}: lengths`, a.length === b.length), a.forEach((v, i) => near(`${what} ${i}`, v, b[i], e)));
const { range, sum } = X, PI = Math.PI, most = (a) => Math.max(...a.map(Math.abs));
const total = (f, lo, hi, n = 20000) => ((hi - lo) / n) * sum(range(n).map((i) => f(lo + ((i + 0.5) * (hi - lo)) / n)));

// Rooms
same("the small room", X.times([1, 0, 0.5], [2, 4]), [2, 4, 1, 2]);
same("undoing 1 + 2z", X.undoing([1, 2], 11).map((v) => 0.01 * v).slice(-1), [10.24], 1e-9);
near("undoing 2 + z", 0.01 * X.undoing([2, 1], 11)[10], 0.000005, 2e-7);
same("swallowed", X.times([1, 1], [1, -1, 1, -1, 1], 5), [1, 0, 0, 0, 0]);
for (const c of [0.3, 0.8, 1.3, 1.8]) {
  const v = X.heard(c), exact = X.times([1, c], X.melody);
  ok("small errors", most(v.map((a, i) => a - exact[i])) <= 0.0500001);
  same("exact from the start", X.fromStart(exact, c), X.melody, 1e-6);
  same("exact from the end", X.fromEnd(exact, c), X.melody, 1e-3);
  if (c < 1) ok("bound from the start", most(X.fromStart(v, c).map((a, i) => a - X.melody[i])) <= 0.05 / (1 - c) + 1e-9);
  else ok("bound from the end", most(X.fromEnd(v, c).map((a, i) => a - X.melody[i])) <= 0.05 / (c - 1) + 1e-9);
}
// Factors: the sum of |h| is bounded or not
near("factors inside", sum(X.undoing(X.times([1, -0.5], [1, 0.4]), 200).map(Math.abs)), sum(X.undoing(X.times([1, -0.5], [1, 0.4]), 100).map(Math.abs)), 1e-9);
ok("factors outside", sum(X.undoing(X.times([1, -0.5], [1, 1.1]), 200).map(Math.abs)) > 1e6);

// The swing
for (const c of [0, 0.15, 0.6]) {
  const e = 1e-4, k = (t) => X.tap(c, t);
  for (const t of [0.5, 2, 7]) near("free", (k(t + e) - 2 * k(t) + k(t - e)) / e / e + (2 * c * (k(t + e) - k(t - e))) / (2 * e) + k(t), 0, 1e-5);
  near("speed 1", k(1e-6) / 1e-6, 1, 1e-5);
  const w = Math.sqrt(1 - c * c), q = Math.exp((-c * PI) / w);
  for (const t of [4, 6, 11]) near("stopped", k(t) + q * k(t - PI / w), 0, 1e-12);
  for (const g of Object.values(X.pushes)) { const x = X.driven(c, g, 9, 9000); near("one tap is enough", X.answer(c, g, 9, 6000), x.at(-1), 2e-3); }
}
for (const g of Object.values(X.pushes)) { const f = (m) => most(range(60).map((i) => X.fromTaps(0.15, X.tapped(0.15, g, 12, m), i / 5) - X.answer(0.15, g, i / 5))); ok("more taps are better", f(40) < f(4)); }
near("crane", 0.5 * Math.sin(5) + 0.5 * Math.sin(5 - PI), 0);

// Rates
for (const [c, p] of [[0.2, 0.5], [0.1, 1], [0.6, 0.05]]) near("price of a tap", total((t) => Math.exp(-p * t) * X.tap(c, t), 0, 120), 1 / (p * p + 2 * c * p + 1), 1e-5);
near("solve", total((t) => Math.exp(-1.5 * t) * (Math.exp(-t) + 2 * Math.exp(-2 * t)), 0, 40), 3 / 3.5 + 1 / (2.5 * 3.5), 1e-5);
{ const x = X.driven(0, Math.sin, 20, 20000); near("own rhythm", x.at(-1), (Math.sin(20) - 20 * Math.cos(20)) / 2, 1e-4); }
{ const [a, late] = X.tone(0.15, 0.8), x = X.driven(0.15, (t) => Math.cos(0.8 * t), 120, 60000); near("a tone", x.at(-1), a * Math.cos(0.8 * 120 - late), 1e-3); }

// Prices
for (const f of Object.values(X.streams)) for (const [n, J] of [[5, 1], [6, 3], [8, 5]]) near("out of the prices", X.mixed(f, n, J), sum(range(n).map((i) => X.factor(n, J, i + 1) * X.price(f, i + 1))), 1e-8);
for (const f of [X.streams.early, X.streams.late]) for (const T of [0.5, 1, 2]) near("the promise", X.mixed(f, 4000, X.least(4000, T)), X.paid(f, T), 0.02);
{ const [n, j] = [6, 2], x = Math.exp(-0.7); near("tickets", X.atLeast(n, j, x) - X.atLeast(n, j + 1, x), 15 * x ** 2 * (1 - x) ** 4, 1e-12); }
ok("a hundred million", Math.max(...range(21).flatMap((j) => range(21 - j).map((l) => X.choose(20, j) * X.choose(20 - j, l)))) > 1e8);
ok("thousands of euros", Math.max(...range(20).map((J) => 1e-4 * sum(range(20).map((i) => Math.abs(X.factor(20, J + 1, i + 1)))))) > 2000);
near("a ripple", 1 / (2 * PI * 365), 1 / 2293.4, 1e-6);

// The worst push
near("6.39", X.bound(0.1), 6.39, 0.005);
near("5.03", 1 / (0.2 * Math.sqrt(0.99)), 5.03, 0.005);
near("5.03 is the best tone", Math.max(...range(2000).map((i) => X.tone(0.1, i / 1000)[0])), 5.025, 1e-3);
for (const c of [0.1, 0.3, 0.6]) {
  near("the area", total((t) => Math.abs(X.tap(c, t)), 0, 120, 200000), X.bound(c), 2e-3);
  near("the worst push", X.driven(c, X.worst(c, 120), 120, 120000).at(-1), X.bound(c), 5e-3);
}

// The hill
for (const b of [1, 0.5, 1 / 3]) {
  const T = (h) => (X.run(b, h).length - 1) * 0.002;
  near(`times for ${b}`, T(1) / T(0.25), 4 ** (b - 0.5), 0.02);
  near("the integral", T(0.5), total((v) => (2 * X.L * b * (0.5 * (1 - v * v)) ** (b - 1) * Math.sqrt(0.5)) / Math.SQRT2, 0, 1, 200000), b < 0.5 ? 0.06 : 0.01);
}
near("twice", total((s) => 2, 0, PI / 2), PI, 1e-9);
{ const r = 0.7, h = 1e-5; for (const a of [0.5, 1.7, 3]) near("cycloid", total((v) => Math.hypot(r * (1 + Math.cos(v)), r * Math.sin(v)), 0, a) ** 2, 8 * r * r * (1 - Math.cos(a)), 1e-6); }
near("two metres", (2 * 9.81) / PI ** 2, 2, 0.02);

// One clap is not enough, and the problems
{ const ring = (k, u) => range(4).map((n) => sum(range(4).map((j) => k[(n - j + 4) % 4] * u[j]))); same("a circle", ring([1, 1, 1, 1], ring([1, -1, 0, 0], [3, 1, 4, 1])), [0, 0, 0, 0]); }
{ const die = [0, 1, 1, 1, 1, 1, 1], a = [0, 1, 2, 2, 1], b = [0, 1, 0, 1, 1, 1, 1, 0, 1]; same("strange dice", X.times(a, b), X.times(die, die)); }
{ const h = X.undoing([1, -1, -1], 12), a = (1 + Math.sqrt(5)) / 2, b = 1 - a; h.forEach((v, n) => near("feedback", v, (a ** (n + 1) - b ** (n + 1)) / Math.sqrt(5), 1e-9)); }
{ const k = (t) => t * Math.exp(-0.3 * t), tau = 8; near("pills", total((t) => sum(range(40).map((n) => k(t + n * tau))), 0, tau, 4000) / tau, 1 / 0.09 / tau, 1e-4); }
console.log(`${done} tests, ${bad} wrong`);
if (bad) throw new Error("The mathematics is wrong.");
