// Tests the mathematics of the pieces, and by numbers what the text says.
import * as X from "./math.js";
let bad = 0, done = 0;
const ok = (what, yes) => (done++, yes || (bad++, console.log("WRONG:", what)));
const near = (what, a, b, e = 1e-9) => ok(`${what}: ${a} for ${b}`, Math.abs(a - b) <= e);
const { range, sum, dot, normal } = X, u = X.dice(17);
const columns = (rows) => rows[0].map((_, j) => rows.map((r) => r[j]));

// Weighing together
X.errors(columns([[1, 1], [1, -1]])).forEach((e) => near("two stones", e, Math.SQRT1_2));
const four = [[1, 1, 1, 1], [1, 1, -1, -1], [1, -1, 1, -1], [1, -1, -1, 1]];
X.errors(columns(four)).forEach((e) => near("four stones", e, 0.5));
const twice = (H) => [...H.map((r) => [...r, ...r]), ...H.map((r) => [...r, ...r.map((v) => -v)])];
X.errors(columns(twice(four))).forEach((e) => near("eight stones", e, 1 / Math.sqrt(8)));
X.errors(columns([[1, 0], [0, 1], [1, 1]])).forEach((e) => near("a, b, a + b", e, Math.sqrt(2 / 3)));
X.errors(columns([[1, 1, 0], [1, 0, 1], [0, 1, 1]])).forEach((e) => near("each pair once", e * e, 0.75));
X.errors(columns([[-1, 1, 1], [1, -1, 1], [1, 1, -1]])).forEach((e) => near("three stones, two pans", e * e, 0.5));
ok("cannot be told", X.errors(columns([[1, 1], [1, 1]])).every((e) => e === Infinity));
for (let k = 0; k < 300; k++) {
  const n = 2 + Math.floor(5 * u()), rows = range(n).map(() => range(n).map(() => Math.floor(3 * u()) - 1));
  ok("never below 1/root n", X.errors(columns(rows)).every((e) => e >= 1 / Math.sqrt(n) - 1e-9));
}
// No square table of signs with perpendicular columns for 3, 5, 6: three columns are enough to see it
for (const n of [3, 5, 6, 7]) {
  const all = range(2 ** n).map((b) => range(n).map((i) => ((b >> i) & 1 ? 1 : -1))), one = range(n).map(() => 1), good = all.filter((c) => dot(c, one) === 0);
  ok(`no three columns for ${n}`, !good.some((c) => good.some((d) => dot(c, d) === 0)));
}

// The shortest list
for (const t of [-0.3, 0, 0.2, 1 / 3, 0.7, 1]) {
  const w = X.listOf(t);
  near("right for a", dot(w, [1, 0, 1]), 1);
  near("right for b", dot(w, [0, 1, 1]), 0);
  near("Pythagoras", dot(w, w), 2 / 3 + 3 * (t - 1 / 3) ** 2);
}
for (let k = 0; k < 200; k++) {
  const W = X.frame(range(3).map(() => range(7).map(() => normal(u)))), a = range(7).map(() => normal(u)), a0 = X.shadow(a, W), y = range(7).map(() => normal(u));
  ok("shorter", dot(a0, a0) <= dot(a, a) + 1e-12);
  near("same as from the shadow of the results", dot(a0, y), dot(a, X.shadow(y, W)), 1e-9);
}
near("0.9", 0.81 + 9 * 0.01, 0.9);

// Places
near("slope", X.slopeError([-1, -1, -1, 1, 1, 1]), 1 / Math.sqrt(6));
for (let k = 0; k < 300; k++) {
  const p = range(6).map(() => 2 * u() - 1), x = 4 * u() - 2;
  ok("no better slope", X.slopeError(p) >= 1 / Math.sqrt(6) - 1e-12);
  const [e] = X.errors([range(6).map(() => 1), p.map((v) => v - x)]);
  near("band", X.band(p, x), e, 1e-7);
}

// What sticks out
near("angles", 3 * (3 / 3) ** 2, 3);
near("two thirds", X.lengthOf([2 / 3, -1 / 3, -1 / 3]) ** 2, 2 / 3);
near("minus one", sum([[1, 1], [1, -1], [-1, 1], [-1, -1]].map(([a, b]) => (a - (a + b) / 2) ** 2 + (b - (a + b) / 2) ** 2)) / 4, 1);
{
  const W = X.frame([range(8).map(() => 1), range(8), range(8).map((i) => i * i)]);
  let s = 0;
  for (let k = 0; k < 20000; k++) s += X.distance2(...((e) => [e, X.shadow(e, W)])(range(8).map(() => Math.sqrt(3) * (2 * u() - 1))));
  near("n - r", s / 20000, 5, 0.06);
}

// Round
near("12.7", Math.tan((85.5 * Math.PI) / 180), 12.706, 1e-3);
{
  let a = 0, b = 0, c = 0;
  const N = 200000;
  for (let k = 0; k < N; k++) {
    const p = normal(u), q = normal(u), m = Math.abs(p + q), h = Math.abs(p - q);
    a += p * q < 0;
    b += m <= 12.706 * h;
    const r = normal(u), M = (p + q + r) / 3, s = Math.sqrt(((p - M) ** 2 + (q - M) ** 2 + (r - M) ** 2) / 2 / 3);
    c += Math.abs(M) <= 4.303 * s;
  }
  near("between", a / N, 0.5, 0.005);
  near("95% of two", b / N, 0.95, 0.002);
  near("95% of three", c / N, 0.95, 0.002);
}
for (const [law, far] of [["normal", 0], ["flat", -1], ["spiked", 1]]) {
  const darts = range(60000).map(() => [X.laws[law](u), X.laws[law](u)]), [p, q] = X.compare(darts), [r, s] = X.compare(darts.map((d) => X.turn(d, Math.PI / 4)));
  near(`${law}: mean square`, sum(darts.map(([x]) => x * x)) / darts.length, 1, 0.03);
  near(`${law}: straight`, p, q, 0.06);
  if (!far) near("normal: turned", r, s, 0.04);
  else ok(`${law}: turned ${r} ${s}`, far * (s - r) > 0.15);
}

// Too good a fit
{
  const y = X.measure(u);
  X.PLACES.forEach((p, i) => near("curve", X.curve(y, p), y[i], 1e-9));
  near("all nine", X.distance2(X.fitted(y, 9), y), 0, 1e-9);
  const mu = X.PLACES.map(X.truth), N = 20000, old = range(9).map(() => 0), fut = range(9).map(() => 0), s2 = X.NOISE ** 2;
  for (let k = 0; k < N; k++) {
    const a = X.measure(u), b = X.measure(u);
    range(9).forEach((i) => {
      const f = X.fitted(a, i + 1);
      old[i] += X.distance2(f, a) / N;
      fut[i] += X.distance2(f, b) / N;
    });
  }
  range(9).forEach((i) => {
    const m = X.distance2(mu, X.fitted(mu, i + 1));
    near(`old ${i + 1}`, old[i], m + (8 - i) * s2, 0.02);
    near(`new ${i + 1}`, fut[i], m + (10 + i) * s2, 0.03);
  });
  ok("three terms are best on average", fut.indexOf(Math.min(...fut)) === 2);
}

// Strangers
for (const [d, far, want] of [[3, 0, 2], [3, 1, 2.25], [4, 2, 3.13], [10, 0, 2], [10, 4, 7.17]]) near(`strangers ${d} ${far}`, X.strangers(d, far, 60000, u).short, want, 0.08);
ok("the first one may lose", X.strangers(10, 3, 40000, u).short1 > 1.5);

for (const mu of [[1, 1, 1, 1, 1], [0, 1, 2, 3, 4]]) {
  let s = 0;
  const N = 60000;
  for (let k = 0; k < N; k++) {
    const y = mu.map((m) => m + normal(u)), a = sum(y) / 5, f = 1 - 2 / sum(y.map((v) => (v - a) ** 2));
    s += sum(y.map((v, i) => (a + f * (v - a) - mu[i]) ** 2)) / N;
  }
  if (mu[1] === mu[0]) near("towards the average", s, 3, 0.08);
  else ok("towards the average", s < 4.95);
}

// Errors of another kind
{
  let s = 0;
  for (let k = 0; k < 8000; k++) s += range(201).map(() => normal(u)).sort((a, b) => a - b)[100] ** 2 / 8000;
  near("the middle one", 1 / s / 201, 2 / Math.PI, 0.04);
}
for (const n of [3, 6]) {
  let a = 0, b = 0;
  const N = 60000;
  for (let k = 0; k < N; k++) {
    const e = range(n).map(() => 2 * u() - 1);
    a += (sum(e) / n) ** 2 / N;
    b += ((Math.max(...e) + Math.min(...e)) / 2) ** 2 / N;
  }
  near("average", a, 1 / (3 * n), 0.003);
  near("middle", b, 2 / ((n + 1) * (n + 2)), 0.003);
}
ok("seventeen times", Math.round(1 / 300 / (2 / (101 * 102))) === 17);
{
  const rows = (n, k) => range(2 ** n).map((b) => range(n).map((i) => ((b >> i) & 1 ? -1 : 1))).filter((s) => s[0] === 1 && range(k).every((j) => X.left(s, j) === 0)).map((s) => s.map((v) => (v > 0 ? "A" : "B")).join(""));
  ok("ABBA", rows(4, 2).join() === "ABBA");
  ok("the only row of eight", rows(8, 3).join() === "ABBABAAB");
}

// Problems
for (const n of [3, 5, 8]) {
  const pairs = range(n).flatMap((i) => range(i).map((j) => [i, j])), W = X.frame(range(n).map((t) => pairs.map(([i, j]) => (i === t) - (j === t)))), direct = pairs.map(([i, j]) => +(i === 1 && j === 0)), best = X.shadow(direct, W);
  near("tournament", dot(best, best), 2 / n);
  pairs.forEach(([i, j], k) => i > 1 && j > 1 && near("others", best[k], 0));
}
near("round the hills", 12 + 7 - 9 - 6, 4);
{
  const f = (t) => (t / 5 / Math.sqrt(2 * Math.PI)) * Math.exp((-t * t) / 2);
  near("0.0484", f(1), 0.0484, 5e-5);
  for (const s of [0.1, 0.3, 0.6, 0.9, 1.2, 3, 20]) {
    let miss = 0;
    for (let k = 0; k < 40000; k++) ((x) => (miss += Math.abs(x - 1) > 11 * Math.abs(x)))(1 + s * normal(u));
    ok(`one measurement, ${s}`, miss / 40000 < 0.0484 + 0.003);
  }
}
// No rule beats the average: the bound for each shift, by integration over the sum of the results
for (const n of [1, 3, 10]) {
  for (const d of [0.5, 0.1, 0.01]) {
    const step = 0.01, z = range(2401).map((i) => (i - 1200) * step), w = z.map((v) => (Math.exp(-v * v / 2) / Math.sqrt(2 * Math.PI)) * step);
    near("mean of (L - 1)^2", sum(z.map((v, i) => w[i] * (Math.exp(d * Math.sqrt(n) * v - (n * d * d) / 2) - 1) ** 2)), Math.exp(n * d * d) - 1, 1e-9);
    ok("below 1/n", d * d / (Math.exp(n * d * d) - 1) < 1 / n);
  }
  near("the bound tends to 1/n", 1e-6 / Math.expm1(n * 1e-6), 1 / n, 1e-5);
}

console.log(`straight-line: ${done} tests, ${bad} wrong`);
if (bad) throw new Error(`${bad} wrong in check.mjs`);
