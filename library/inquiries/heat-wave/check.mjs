// Tests the mathematics of the pieces, and by numbers what the text says.
import * as X from "./math.js";
let bad = 0, done = 0;
const ok = (what, yes) => (done++, yes || (bad++, console.log("WRONG:", what)));
const near = (what, a, b, e = 1e-9) => ok(`${what}: ${a} for ${b}`, Math.abs(a - b) <= e);
const { range, sum } = X, PI = Math.PI, most = (a) => Math.max(...a);
const total = (f, lo, hi, n = 4000) => ((hi - lo) / n) * sum(range(n).map((i) => f(lo + ((i + 0.5) * (hi - lo)) / n)));

// The string
for (const a of [1 / 3, 0.2, 0.5, 0.77]) {
  const F = X.plucked(a), v = 1 / (2 * a * (1 - a));
  for (const x of [0.1, 0.35, 0.5, 0.9]) {
    near("mirrored after 1", X.strung(F, x, 1), -F(1 - x));
    near("home after 2", X.strung(F, x, 2), F(x));
    for (const t of [0.013, 0.31, 0.77, 1.43]) {
      const s = Math.abs(X.strung(F, x, t + 1e-6) - X.strung(F, x, t)) / 1e-6;
      ok(`still or one speed: ${s}`, s < 1e-5 || Math.abs(s - v) < 1e-4);
      near("walls", X.strung(F, 0, t), 0);
      near("walls", X.strung(F, 1, t), 0);
    }
  }
  for (const m of [2, 3, 4, 5]) for (const t of [0, 0.2, 0.9]) near("still under the finger", X.strung(X.fingered(F, m), 1 / m, t), 0);
}
range(5).forEach((i) => near("straight photograph", X.strung(X.plucked(0.5), i / 5, 0.5), 0));
near("pluck at a third", 1 / (2 * (1 / 3) * (2 / 3)), 9 / 4);
for (const m of [2, 3, 4, 5]) for (const a of [0.2, 0.25, 1 / 3, 0.4, 0.5, 0.6, 0.31]) {
  const G = X.fingered(X.plucked(a), m), top = most(range(500).map((i) => Math.abs(G(i / 500)))), whole = Math.abs(a * m - Math.round(a * m)) < 1e-9;
  ok(`silence for ${a}, ${m}`, whole === top < 1e-9);
}
for (const [p, q] of [[1, 2], [1, 3], [2, 5]]) range(30).forEach((i) => near("blind spot", X.strung((s) => Math.sin(q * PI * s), p / q, i / 17), 0));
range(9).forEach((i) => { const h = (t) => X.strung(X.plucked(0.3), 0.41, t); near("runs back", h(2 - i / 9), h(i / 9)); });

// The clap
for (const d of [1.5, 3, 7]) for (const t of [d - 0.9, d - 0.3, d, d + 0.8]) {
  // the mean over the sphere by thin bands: the part whose points lie in the ball
  const mean = total((c) => (t * t + d * d - 2 * t * d * c < 1 ? 0.5 : 0), -1, 1, 200000);
  near("space", X.heardSpace(d, t), t * mean, 1e-3);
}
for (const [d, t] of [[3, 3], [3, 5], [2, 9]]) {
  let s = 0;
  const n = 800;
  for (let i = 0; i < n; i++) for (let j = 0; j < n; j++) { const x = -1 + (2 * i + 1) / n, y = -1 + (2 * j + 1) / n, r = t * t - (d + x) ** 2 - y * y; if (x * x + y * y < 1 && r > 0) s += 4 / n / n / Math.sqrt(r); }
  near("plane", X.heardPlane(d, t), s / (2 * PI), 5e-3);
}
near("long time in the plane", X.heardPlane(3, 200) * 400, 1, 1e-3);
near("line", X.heardLine(3, 9), 1);

// Heat
for (const t of [0.3, 1, 4]) {
  const f = (y) => (Math.abs(y) < 1 ? 1 - y * y : 0) + (Math.abs(y - 3) < 0.5 ? 2 : 0), M = total(f, -1, 4), c = total((y) => y * f(y), -1, 4) / M, V = total((y) => (y - c) ** 2 * f(y), -1, 4) / M;
  const u = (x) => total((y) => X.bell(x - y, t) * f(y), -1, 4, 700), xs = range(500).map((i) => -20 + 0.09 * i);
  const vals = xs.map(u), m = 0.09 * sum(vals);
  near("total", m, M, 1e-3);
  near("spread", (0.09 * sum(xs.map((x, i) => (x - c) ** 2 * vals[i]))) / m, V + 2 * t, 2e-2);
  ok("forgetting", most(xs.map((x, i) => Math.abs(vals[i] - M * X.bell(x - c, t)))) <= (V / (4 * t)) * M * X.bell(0, t));
}
near("twins", X.two(0, 25) / X.one(0, 25), Math.exp(-0.01));
ok("warmest at x x / 2", X.bell(1, 0.5) > X.bell(1, 0.49) && X.bell(1, 0.5) > X.bell(1, 0.51));
near("million years", (7000 * 50) ** 2 / (400 * PI) / 1e6, 97.5, 0.05);
near("one wave", Math.exp(-0.1 * PI ** 2), 0.373, 1e-3);
near("ten waves", Math.log10(Math.exp(-10 * PI ** 2)), -42.86, 0.01);

// Yesterday
for (const [p, q] of [["hill", "two"], ["two", "step"], ["hill", "step"]]) {
  const b = X.shares(X.start(p), 60).map((v, i) => v - X.shares(X.start(q), 60)[i]), E = (t) => sum(X.fromShares(b, t).map((v) => v * v)) / X.N, T = 0.08;
  for (const t of [0.005, 0.02, 0.04, 0.07]) ok("convex", E(t) <= E(0) ** (1 - t / T) * E(T) ** (t / T) * (1 + 1e-9));
}

// The plate
for (const z of [[0, 0], [0.35, 0.2], [-0.7, 0.5], [0.1, -0.9]]) for (const [a, b] of [[3.9, 5.3], [0.2, 4], [1, 1.4]]) {
  near("shadow", X.plateHeat(z, a, b), X.poisson(z, a, b, 20000), 1e-3);
  const r = 0.5 * (1 - Math.hypot(...z));
  near("mean over a circle", total((w) => X.plateHeat([z[0] + r * Math.cos(w), z[1] + r * Math.sin(w)], a, b), 0, 2 * PI, 400) / (2 * PI), X.plateHeat(z, a, b), 1e-6);
}
ok("an hour", Math.exp(-3600 / 4.35 / 50) / Math.cos(1) < 1e-6);
near("3.6 minutes", (50 * 4.35) / 60, 3.6, 0.05);

// Two films
for (const t of [0.3, 1, 2]) for (const x of [0.31, 0.7, 1.2, 2.2]) for (const [w, f] of [[1, X.film1], [2, X.film2]]) if (Math.abs(x - 0.5 - t / 2) > 0.1) near(`little friction ${w} ${x} ${t}`, X.rubbed(w, x, t, 0.0015, 6000), f(x, t), 0.03);
for (const e of [0.3, 0.05]) near("a twelfth", e * total((z) => (X.wave(z + 1e-5, 0, e) - X.wave(z - 1e-5, 0, e)) ** 2 / 4e-10, -40 * e, 40 * e), 1 / 12, 1e-5);
const off = (t, e) => most(range(121).map((i) => { const x = t / 2 - 1 + i / 48; return Math.abs(X.rubbed(1, x, t, e) - X.rubbed(2, x, t, e)); }));
near("two in ten thousand", off(3, 0.02), 2.05e-4, 3e-5);
near("four in a thousand", off(3, 0.1), 4.1e-3, 3e-4);
// Only the total is left: the least H for falling starts
for (const f of [(y) => 1 - y, (y) => (1 - y) ** 3, (y) => 1 - y ** 4, (y) => (y < 0.3 ? 1 : 0.2), (y) => (y < 0.8 ? 0.6 : 0.1)]) {
  const n = 400, S = [0];
  range(n).forEach((i) => S.push(S[i] + f((i + 0.5) / n) / n));
  const M = S[n];
  for (const t of [2, 2.5, 6]) for (const dx of [-0.3, -0.01, 0.01, 0.3]) {
    const x = M + t / 2 + dx, H = S.map((s, i) => (x - i / n) ** 2 / (2 * t) + s);
    ok("only the total", Math.min(...H) >= Math.min(x - t / 2, M) - 1e-9);
  }
}
// The cellar
const a = Math.sqrt((2 * PI) / 3.156e7 / 1e-6);
near("seven metres", PI / a, 7, 0.1);
near("4.3 per cent", Math.exp(-PI), 0.043, 3e-4);
console.log(`${done} tests, ${bad} wrong`);
if (bad) throw new Error("The mathematics is wrong.");
