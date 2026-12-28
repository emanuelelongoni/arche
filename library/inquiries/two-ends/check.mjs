// Tests the mathematics of the pieces, and by numbers what the text says.
import * as X from "./math.js";
let bad = 0, done = 0;
const ok = (what, yes) => (done++, yes || (bad++, console.log("WRONG:", what)));
const near = (what, a, b, e = 1e-9) => ok(`${what}: ${a} for ${b}`, Math.abs(a - b) <= e);
const { range, sum, ropes, PLACES } = X, all = Object.entries(ropes), PI = Math.PI;
const simpson = (f, n = 2000) => sum(range(n + 1).map((i) => f(i / n) * (i === 0 || i === n ? 1 : i % 2 ? 4 : 2))) / (3 * n);

// Rest
near("0.231", X.yielding(ropes.stair, 3 / 7, 1 / 7), Math.log(2) / 3, 1e-4);
for (const [x, s] of [[0.2, 0.7], [0.5, 0.5], [0.9, 0.3]]) {
  near("triangle", X.yielding(ropes.even, x, s), Math.min(x, s) * (1 - Math.max(x, s)), 1e-9);
  for (const [, r] of all) near("exchange", X.yielding(r, x, s), X.yielding(r, s, x), 1e-12);
}
for (const [name, r] of all) {
  const R = X.lower(r, 1), g = PLACES.map((s) => X.yielding(r, s, s));
  near(`${name}: greatest value R/4`, Math.max(...g), R / 4, 1e-4);
  // the hidden rope: u1 from g
  const top = g.indexOf(Math.max(...g));
  PLACES.forEach((s, i) => i % 40 === 0 && Math.abs(i - top) > 20 && near(`${name}: recovered`, (R + (i < top ? -1 : 1) * Math.sqrt(Math.max(0, R * R - 4 * R * g[i]))) / 2, X.lower(r, s), 1e-6));
}

// Pushing in time
near("against the push", X.driven(1.5 * PI, 0.5, 0.5), -1 / (3 * PI));
near("slow", X.driven(1e-3, 0.5, 0.5), 0.25, 1e-6);
for (const w of [1, 4, 8.3]) near("tangent", X.driven(w, 0.5, 0.5), Math.tan(w / 2) / (2 * w));

// Tones
range(6).forEach((i) => near("even string", X.tone(ropes.even, i + 1), ((i + 1) * PI) ** 2, 1e-3 * (i + 1) ** 2));
[5.035, 20.519, 46.346, 82.509].forEach((t, i) => near("stairwell", X.tone(ropes.stair, i + 1), t, 0.002));
[1, 2.019, 3.034, 4.048].forEach((t, i) => near("rhythms", Math.sqrt(X.tone(ropes.stair, i + 1) / X.tone(ropes.stair, 1)), t, 6e-4));
for (const [name, r] of all) {
  let last = 0;
  for (let l = 1; l < 200; l += 7) ((a) => (ok(`${name}: the last angle grows`, a > last), (last = a)))(X.lastAngle(r, l));
  for (let n = 1; n <= 8; n++) {
    const u = X.shape(r, n);
    near(`${name}: zeros`, sum(u.slice(2, -2).map((v, i) => +(v * u[i + 1] < 0))), n - 1, 0);
    ok(`${name}: arrives`, Math.abs(u.at(-1)) < 1e-4);
    for (let m = 1; m <= 8; m++) near(`${name}: perpendicular ${m} ${n}`, X.product(r, u, X.shape(r, m)), +(m === n), 2e-4);
  }
  const { Y } = X.shot(r, 30), z = X.shot(r, 30), e = 1e-3, r2 = z.X.at(-1) ** 2 + z.Y.at(-1) ** 2;
  near(`${name}: how fast the last angle grows`, (r2 * (X.lastAngle(r, 30 + e) - X.lastAngle(r, 30 - e))) / (2 * e), X.product(r, Y, Y), 1e-5);
}

// Mixtures and sums
for (const [name, r] of all) {
  const k = 144, f = PLACES.map((v) => X.yielding(r, v, k / 480)), E = f[k];
  for (const n of [1, 3, 8]) {
    const rest = f.map((v, i) => v - X.mixture(r, k, n)[i]);
    ok(`${name}: remainder ${n}`, X.product(r, rest, rest) <= E / X.tone(r, n + 1) + 1e-9);
    near(`${name}: E of the remainder`, rest[k], E - sum(range(n).map((i) => X.shape(r, i + 1)[k] ** 2 / X.tone(r, i + 1))), 1e-9);
  }
  near(`${name}: share`, X.product(r, f, X.shape(r, 2)), X.shape(r, 2)[k] / X.tone(r, 2), 1e-4);
  const t = range(14).map((i) => X.tone(r, i + 1)), T = X.meanYield(r), c = Math.sqrt(t[13]) / 14;
  // the rest of the sum, as if the tones went on like squares
  near(`${name}: sum of all`, sum(t.map((v) => 1 / v)) + 1 / (c * c * 14.5), T, 1e-3 * T);
}
near("9/7 - 2/ln 8", X.meanYield(ropes.stair), 9 / 7 - 2 / Math.log(8), 1e-5);
near("0.3239", 9 / 7 - 2 / Math.log(8), 0.3239, 5e-5);
near("first bound", simpson((x) => (1 / 7 + x) * (1 - 2 * x) ** 2) / simpson((x) => (x * (1 - x)) ** 2), 90 / 14, 1e-6);
{
  const r = ropes.stair, T2 = simpson((x) => simpson((s) => X.yielding(r, x, s) ** 2, 100), 100);
  near("T2", T2, 0.04257, 5e-5);
  ok("bounds", Math.floor(100 / Math.sqrt(T2)) === 484 && 0.32392 / T2 < 7.61 && 0.32392 / T2 > 7.6);
  near("1/90", simpson((x) => simpson((s) => X.yielding(ropes.even, x, s) ** 2, 100), 100), 1 / 90, 1e-5);
}

// The last angle and the time of a wave
for (const [name, r] of all) {
  const T = simpson((x) => Math.sqrt(r.w(x) / r.p(x))), pw = (x) => Math.log(r.p(x) * r.w(x)), D = sum(range(2000).map((i) => Math.abs(pw((i + 1) / 2000) - pw(i / 2000)))) / 4;
  for (let n = 1; n <= 12; n++) ok(`${name}: rhythm ${n}`, Math.abs(Math.sqrt(X.tone(r, n)) * T - n * PI) <= D + 2e-3);
  if (name === "stair") near("1.382", T, 1.382, 5e-4), near("2.273", PI / T, 2.273, 5e-4), near("2.271", Math.sqrt(X.tone(r, 4)) / 4, 2.271, 5e-4);
}
near("softest", (Math.sqrt(8) - 1) / 7, 0.26, 2e-3);
{
  const r = ropes.stair, step = (f) => range(241).map((i) => simpson((s) => X.yielding(r, i / 240, s) * f[Math.round(240 * s)], 240));
  let f = range(241).map(() => 1);
  for (let k = 1; k <= 4; k++) {
    const g = step(f);
    near(`again ${k}`, f[120] / g[120], [4.48, 5.02, 5.04, 5.04][k - 1], 0.005);
    f = g;
  }
}
near("the drum", 2 * Math.sqrt(1.4458), 2.4048, 1e-4);

// The chain
[1.4458, 7.6178, 18.7218, 34.76].forEach((t, i) => near("chain", X.CHAIN[i], t, 8e-5));
[0.692, 0.131, 0.053, 0.029, 0.018, 0.012, 0.009].forEach((t, i) => near("threads", 1 / X.CHAIN[i], t, 6e-4));
near("four threads", sum(X.CHAIN.slice(0, 4).map((t) => 1 / t)), 0.905, 6e-4);
near("a third", 1 - Math.log(10001) / Math.log(1000001), 1 / 3, 1e-3);
near("all threads", sum(X.CHAIN.map((t) => 1 / t)) + 4 / PI ** 2 / 12.25, 1, 1e-3);
for (const x of [0.2, 0.7]) {
  const e = 1e-4, u = (v) => X.B(9 * v), d = (v) => (u(v + e) - u(v - e)) / (2 * e);
  near("equation of the chain", ((x + e) * d(x + e) - (x - e) * d(x - e)) / (2 * e) + 9 * u(x), 0, 1e-4);
}

// A rope without tones
for (const l of [0.3, 2, 9]) for (const x of [0.1, 0.5]) {
  const k = Math.sqrt(l - 0.25), u = (v) => Math.sin(k * Math.log(v)) / Math.sqrt(v), e = 1e-4, d = (v) => (u(v + e) - u(v - e)) / (2 * e);
  near("pull like the square", ((x + e) ** 2 * d(x + e) - (x - e) ** 2 * d(x - e)) / (2 * e) + l * u(x), 0, 1e-2);
}

// Problems
near("odd squares", sum(range(20000).map((i) => 1 / (2 * i + 1) ** 2)), PI ** 2 / 8, 2e-5);
{
  const thick = { p: ropes.stair.p, w: (x) => 1 + Math.max(0, x - 0.6) };
  for (let n = 1; n < 6; n++) ok("thicker is lower", X.tone(thick, n) < X.tone(ropes.stair, n));
}
{
  const x = 0.1, y = simpson((v) => (v >= 1 ? 0 : ((t) => (x * Math.exp(-t)) / (1 + x * t) / (1 - v) ** 2)(v / (1 - v))), 20000);
  let s = 0, a = x;
  for (let n = 0; n <= 25; n++) {
    ok("the first n terms", Math.abs(s - y) <= Math.abs(a) + 1e-12);
    if (n === 10) near("0.000036", Math.abs(a), 3.6288e-5, 1e-12);
    if (n === 9) near("0.000036", Math.abs(a), 3.6288e-5, 1e-12);
    s += a;
    a *= -(n + 1) * x;
  }
}
console.log(`two-ends: ${done} tests, ${bad} wrong`);
if (bad) throw new Error(`${bad} wrong in check.mjs`);
