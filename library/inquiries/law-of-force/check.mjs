// Tests the mathematics of the pieces, and by numbers what the text says.
import * as X from "./math.js";
let bad = 0, seed = 7;
const ok = (what, yes) => yes || (bad++, console.log("WRONG:", what));
const near = (what, a, b, e = 1e-9) => ok(`${what}: ${a} for ${b}`, Math.abs(a - b) <= e);
const u = () => ((seed = (seed * 48271) % 2147483647) / 2147483647), { range, TAU } = X, PI = Math.PI;
const go = (f, s, T, n = 4000) => { for (let i = 0; i < n; i++) s = X.rungeKutta(f, s, T / n); return s; };

// Sparks: sphere, bell
for (let k = 0; k < 300; k++) {
  const a = TAU * u(), t = 3 * u(), [x, y] = X.thrown(a, t);
  near("sphere", Math.hypot(x, y + t * t / 2), t); ok("under the bell", y <= X.ceiling(x) + 1e-12);
  const r = 2 * u() - 1, z = X.ceiling(r) - u(), b = 1 - z, D = b * b - (r * r + z * z), tau = 2 * (b + Math.sqrt(D));
  near("reached", r * r + (z + tau / 2) ** 2, tau, 1e-9);
}
// Linear laws
for (const k of [-1, 0, 1]) { const p = [0.3, 0.7], v = [0.2, -1.1], s = go(([x, y, a, b]) => [a, b, k * x, k * y], [...p, ...v], 2); X.linear(k, p, v, 2).forEach((q, i) => near("linear", q, s[i], 1e-9)); }
// The Moon
const T = 27.3 * 86400, moon = (4 * PI * PI * 3.84e8) / T ** 2;
near("moon", moon, 0.00272, 1e-5); near("3600", 9.8 / moon, 3600, 12); near("in a minute", moon * 1800, 4.9, 0.02);
near("tunnel", Math.PI * Math.sqrt(6.37e6 / 9.8), 2533, 1);
// Gravity
for (let k = 0; k < 40; k++) {
  const w = 0.8 + 0.4 * u(), a = 0.5 + 2 * u(), t = 6 * u(), s = go(([x, y, p, q]) => { const r = Math.hypot(x, y) ** -3; return [p, q, -x * r, -y * r]; }, [1, 0, w * Math.cos(a), w * Math.sin(a)], t), q = X.orbit(w, a, t), A = X.axis(w);
  near("orbit", Math.hypot(q[0] - s[0], q[1] - s[1]), 0, 1e-6);
  const back = X.orbit(w, a, TAU * A ** 1.5); near("comes back", Math.hypot(back[0] - 1, back[1]), 0, 1e-9);
  const way = range(3000).map((i) => X.orbit(w, a, (TAU * A ** 1.5 * i) / 3000)), sum = way.map(([x, y]) => Math.hypot(x, y) + Math.hypot(x - 1, y));
  ok("inside the ellipse", Math.max(...sum) <= 4 * A - 1 + 1e-9);
  near("nearest", Math.min(...way.map((q) => Math.hypot(...q))), X.nearest(w, a), 1e-4);
  // the circle of velocities
  const l = w * Math.sin(a), th = Math.atan2(s[1], s[0]), c = [s[2] + Math.sin(th) / l, s[3] - Math.cos(th) / l];
  near("circle of velocities", Math.hypot(c[0] - w * Math.cos(a), c[1] - (w * Math.sin(a) - 1 / l)), 0, 1e-6);
}
// every point of the ellipse is reached
for (let k = 0; k < 300; k++) {
  const A = 1, P = [1, 0], x = [4 * u() - 1.5, 3 * u() - 1.5], r = Math.hypot(...x), d = Math.hypot(x[0] - 1, x[1]);
  if (r + d <= 4 * A - 1) ok("circles meet", d <= 2 * A - 1 + 2 * A - r + 1e-12 && d >= Math.abs(2 * A - 1 - (2 * A - r)) - 1e-12);
}
// Valleys
for (const k of [0, 0.3, 0.75]) for (const a of [0.3, 1.2]) {
  near("back in time", X.tilted(k, a, TAU)[0], X.tilted(k, a, 0)[0], 1e-9);
  const sOf = (x) => (k ? (-1 + Math.sqrt(1 + 2 * k * x)) / k : x), x0 = a + (k * a * a) / 2, s = go(([x, v]) => { const q = sOf(x); return [v, -q / (1 + k * q)]; }, [x0, 0], 2.5);
  near("moves by the law", s[0], X.tilted(k, a, 2.5)[0], 1e-8);
}
{ // the formulas for T and W, for U = x^4 on the right and x^2 on the left: substitution h = E sin²
  const W = (h) => h ** 0.25 + h ** 0.5, dW = (h) => h ** -0.75 / 4 + h ** -0.5 / 2, N = 20000;
  const Tm = (E) => { let s = 0; for (let i = 0; i < N; i++) { const q = ((i + 0.5) / N) ** 2 * (PI / 2), h = E * Math.sin(q) ** 2; s += Math.SQRT2 * dW(h) * 2 * Math.sqrt(E) * Math.sin(q) * (((i + 0.5) / N) * PI) / N; } return s; };
  // direct: twice the sum of dx/v on both sides
  const direct = (E) => { const M = 200000; let s = 0; for (const [f, e] of [[(x) => x ** 4, E ** 0.25], [(x) => x ** 2, E ** 0.5]]) for (let i = 0; i < M; i++) { const q = ((i + 0.5) / M) * (PI / 2); s += (2 * e * Math.cos(q) * (PI / 2 / M)) / Math.sqrt(2 * (E - f(e * Math.sin(q)))); } return s; };
  near("time formula", Tm(0.7), direct(0.7), 2e-3);
  let w = 0; const H = 0.7, M = 300; for (let i = 0; i < M; i++) { const q = ((i + 0.5) / M) * (PI / 2); w += (direct1(H * Math.sin(q) ** 2) * 2 * Math.sqrt(H) * Math.sin(q) * (PI / 2)) / M; }
  function direct1(E) { return (dWbeta(0.25) * E ** -0.25 + dWbeta(0.5)) * Math.SQRT2; }
  function dWbeta(c) { let s = 0; const K = 4000; for (let i = 0; i < K; i++) { const z = (i + 0.5) / K, q = z ** 4 * (PI / 2); s += c * 2 * Math.sin(q) ** (2 * c - 1) * (4 * z ** 3 * (PI / 2)) / K; } return s; }
  near("widths from times", w / (Math.SQRT2 * PI), W(H), 2e-3);
}
// Magnetic field
for (const w of [[0, 0], [1, 0], [0.3, -1]]) { const s = go(([x, y, a, b]) => [a, b, -b + 0.5, a], [0, 0, ...w], 5); X.drifting(w, 0.5, 5).forEach((q, i) => near("drift", q, s[i], 1e-9)); }
near("as far as the diameter", Math.max(...range(7000).map((i) => X.drifting([0, 0], 0.5, i / 1000)[0])), 1, 1e-5); near("to the side", X.drifting([0, 0], 0.5, TAU)[1], PI, 1e-9);
for (let i = 0; i < 20; i++) { const a = TAU * u(), v = 2 * u(), t = 7 * u(); near("chord", Math.hypot(...X.drifting([v * Math.cos(a), v * Math.sin(a)], 0, t)), 2 * v * Math.abs(Math.sin(t / 2)), 1e-9); }
// The patch
for (const how of Object.keys(X.forces)) {
  let p = X.edge([-1, 0.9], 0.4, 150); const a0 = X.area(p); near("begin", a0, 0.64);
  for (let i = 0; i < 200; i++) p = p.map((s) => X.pendulumStep(how, s, 0.02));
  near(`area under ${how}`, X.area(p), how === "friction" ? a0 * Math.exp(-1) : a0, 1e-3);
  ok(`in the picture ${how}`, p.every(([x, v]) => x < 4.9 && x > -3 && Math.abs(v) < 2.5) || console.log(how, Math.max(...p.map((q) => q[0])), Math.max(...p.map((q) => q[1]))));
}
// The body that sets off
for (const t of [0.5, 2, 9]) near("t^4/144", (12 * t * t) / 144, Math.sqrt(t ** 4 / 144), 1e-12);
// Three bodies
for (let k = 0; k < 20; k++) {
  const m = range(3).map(() => u() * 5), x = range(3).map((i) => [Math.cos((TAU * i) / 3) + 2, Math.sin((TAU * i) / 3)]), M = m[0] + m[1] + m[2], d = Math.sqrt(3), c = [0, 1].map((j) => x.reduce((s, q, i) => s + m[i] * q[j], 0) / M);
  x.forEach((q, i) => [0, 1].forEach((j) => near("triangle", x.reduce((s, r, l) => s + (l === i ? 0 : (m[l] * (r[j] - q[j])) / d ** 3), 0), (M * (c[j] - q[j])) / d ** 3)));
}
// Your turn
near("2.17 seconds", (3 * 5560) / 7700, 2.17, 0.005); near("16.7", (3 * 5560) / 1000, 16.7, 0.05); near("seen from the station", X.spanner(1, 0, X.ROUND)[0], -3 * X.ROUND, 1e-6);
{ const al = 0.5, roof = (x) => -3 + Math.tan(al) * x; let best = [1e9]; for (let i = -1500; i <= 1500; i++) { const a = i / 1000, c = Math.cos(a), s = Math.sin(a), L = 3 / (c + Math.tan(al) * s); if (L > 0) { const t = Math.sqrt((2 * L) / c); if (t < best[0]) best = [t, a]; } } near("quickest chute halves the angle", best[1], al / 2, 1.1e-3); }
ok("one part in 2500", Math.round(1 / 0.02 ** 2) === 2500);
if (bad) throw new Error(`${bad} wrong in law-of-force`);
console.log("law-of-force: the numbers hold");
