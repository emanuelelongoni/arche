// Tests the mathematics of the pieces, and by numbers what the text says.
import * as X from "./math.js";
let bad = 0, done = 0;
const ok = (what, yes) => (done++, yes || (bad++, console.log("WRONG:", what)));
const near = (what, a, b, e) => ok(`${what}: ${a} for ${b}`, Math.abs(a - b) <= e);
const { range, choose: C } = X, sum = (l) => l.reduce((a, b) => a + b, 0), u = X.dice(11);
const subsets = (n, k) => (k === 0 ? [[]] : range(n - k + 1).map((i) => i + k).flatMap((top) => subsets(top - 1, k - 1).map((s) => [...s, top])));
const mean = (l, f) => sum(l.map(f)) / l.length;

// The box: every draw from small boxes
for (const [N, k] of [[4, 4], [6, 2], [9, 3], [12, 4], [20, 4], [40, 4]]) {
  const all = subsets(N, k), max = (s) => s[k - 1];
  near("number of draws", all.length, C(N, k), 1e-6);
  near("mean of the largest", mean(all, max), (k * (N + 1)) / (k + 1), 1e-9);
  near("largest is right on average", mean(all, X.rules.largest), N, 1e-9);
  near("average is right on average", mean(all, X.rules.average), N, 1e-9);
  for (let g = 0; g <= k; g++) near("gaps alike", mean(all, (s) => (g === k ? N + 1 : s[g]) - (g ? s[g - 1] : 0)), (N + 1) / (k + 1), 1e-9);
  if (k === 4) {
    const err = (r) => mean(all, (s) => (r(s) - N) ** 2);
    near("square error of G", err(X.rules.largest), ((N - 4) * (N + 1)) / 24, 1e-8);
    ok("the smaller rule from 9 on", err((s) => 1.2 * max(s) - 1) < err(X.rules.largest) === N >= 9);
    if (N === 40) {
      near("7.8", Math.sqrt(err(X.rules.largest)), 7.8, 0.05);
      near("11.1", Math.sqrt(err(X.rules.average)), 11.1, 0.05);
      near("59.4", err((s) => 1.2 * max(s) - 1), 59.4, 0.05);
      near("61.5", err(X.rules.largest), 61.5, 0.05);
      ok("impossible answers in more than one of six", mean(all, (s) => +(X.rules.average(s) < max(s))) > 1 / 6);
    }
    for (const m of [6, 11, 17]) if (m <= N) near("averaging improves", mean(all.filter((s) => max(s) === m), X.rules.average), (5 * m) / 4 - 1, 1e-9);
  }
}
for (const N of [8, 9, 10]) ok("border at 9", ((N + 1) ** 2 / 625 + ((576 / 625) * (N - 4) * (N + 1)) / 24 < ((N - 4) * (N + 1)) / 24) === N >= 9);
near("3654", C(29, 3), 3654, 0);
for (const a of [0.3, 1, 2.5]) near("telephone", sum(range(60).map((k) => (-1) ** k * Math.exp(-a) * range(k).reduce((p, i) => (p * a) / (i + 1), 1))), Math.exp(-2 * a), 1e-9);
{
  const c = X.contest(4000, () => 40, u);
  ok("contest", Math.abs(c.largest - 7.84) < 0.5 && Math.abs(c.average - 11.09) < 0.6);
}

// Shopping: all 2^11 baskets
near("prices", sum(X.price), 1, 1e-12);
near("worths", sum(X.worth), 1, 1e-12);
{
  let best = [0, 0];
  for (let b = 0; b < 2048; b++) {
    const set = X.totals.filter((_, i) => (b >> i) & 1), [p, w] = X.basket(set);
    if (p <= 6 / 36 + 1e-9 && w > best[0]) best = [w, set.join()];
  }
  near("best basket", best[0], 0.46, 1e-9);
  ok("which", best[1] === "10,11,12");
  near("nine", X.worth[10] / X.price[10], 9, 1e-9);
  near("1.8", X.worth[9] / X.price[9], 1.8, 1e-9);
  near("1.32", X.worth[8] / X.price[8], 1.32, 1e-9);
  near("a two", X.worth[0], 0.01, 1e-12);
}
near("seven in a thousand", X.atMost(30, 100), 0.00699, 1e-5);
ok("3.9 million", C(100, 4) > 3.9e6);
near("43", C(100, 4) / C(40, 4), 43, 0.2);
near("36%", 45 / 125, 0.36, 1e-12);

// Watching
for (const m of [1, 2, 5, 12]) {
  const rows = range(2 ** m).map((b) => m - 2 * b.toString(2).replace(/0/g, "").length);
  near("S^2", mean(rows, (s) => s ** 2), m, 1e-9);
  near("S^4", mean(rows, (s) => s ** 4), 3 * m * m - 2 * m, 1e-9);
  ok("3/32", mean(rows, (s) => +(s >= Math.sqrt(m) / 2)) >= 3 / 32);
}
{
  const w = range(400).map(() => X.watcher(1e5, u)), by = (n, key) => w.filter((x) => x[key] && x[key] <= n).length / 400;
  near("after 20 tosses", by(20, "over"), 0.05, 0.035);
  near("four in ten", by(1000, "over"), 0.43, 0.08);
  near("seven in ten", by(1e5, "over"), 0.69, 0.08);
  ok("the fortune", by(1e5, "rich") < 0.08);
}
near("0.073", (1 + 12 + 66 + 220) / 4096, 0.073, 5e-4);
near("0.033", (1 + 11 + 55) / 2048, 0.033, 5e-4);
near("1.43", Math.exp(X.learner(12, 9)), 1.43, 0.005);
for (const n of [1, 5, 12]) {
  near("fair for the learner", sum(range(n + 1).map((k) => (C(n, k) / 2 ** n) * Math.exp(X.learner(n, k)))), 1, 1e-9);
  for (let k = 0; k <= n; k++) {
    const s = k / n, pow = (a, b) => (b === 0 ? 1 : a ** b);
    ok("the learner's floor", Math.exp(X.learner(n, k)) >= (2 * pow(s, s) * pow(1 - s, 1 - s)) ** n / (n + 1) - 1e-9);
  }
}
ok("the bar rises", X.learnerBar(1e5) > X.learnerBar(1000) && X.learnerBar(1000) > 3);

// Rows and columns
ok("30 to 61", X.column(30, 0.05).join() === "30,61");
near("0.0525", X.atMost(30, 61), 0.0525, 1e-4);
near("0.0491", X.atMost(30, 62), 0.0491, 1e-4);
for (const a of [0.2, 0.1, 0.05, 0.01]) for (let N = 4; N <= 130; N++) {
  const from = X.rowFrom(N, a);
  ok("the promise in each row", 1 - (from > 4 ? X.atMost(from - 1, N) : 0) >= 1 - a - 1e-12);
  for (const m of [4, 17, N]) if (m <= N) ok("rows and columns agree", X.allowed(m, N, a) === (X.column(m, a)[1] >= N));
}
ok("0.0295", 0.9705 ** 100 > 0.05 && 0.9704 ** 100 < 0.05);
ok("three in n", Math.exp(-3) < 0.05);

// Weighed boxes
{
  const at = (N) => 1 / C(N, 4), P = (top) => {
    const w = range(top + 1).map((N) => (N < 30 ? 0 : at(N))), s = sum(w);
    return w.map((x) => x / s);
  };
  near("17.8", at(30) / at(60), 17.8, 0.01);
  near("0.92", sum(P(100).slice(0, 62)), 0.92, 0.002);
  near("41.0", sum(P(100).map((p, N) => p * N)), 41, 0.05);
  near("43.5", sum(P(1000).map((p, N) => p * N)), 43.5, 0.05);
  const q = X.posterior(X.priors.printer, 4, 30);
  P(100).forEach((p, N) => near("posterior", q[N], p, 1e-9));
  for (const name in X.priors) for (const [k, m] of [[4, 30], [9, 71], [24, 73]]) {
    const r = X.posterior(X.priors[name], k, m), [a, b] = X.middle(r);
    near("all chances", sum(r), 1, 1e-9);
    ok(`95% in the middle: ${name} ${k}`, sum(r.slice(a, b + 1)) >= 0.95 - 1e-9);
  }
}
// The duel, exactly, by all rows of up to 12 letters from two
{
  const p = 0.7, q = 0.5, rho = Math.sqrt(p * q) + Math.sqrt((1 - p) * (1 - q));
  for (const n of [1, 4, 12]) {
    const R = (k) => (q ** k * (1 - q) ** (n - k)) / (p ** k * (1 - p) ** (n - k)), P = (k) => C(n, k) * p ** k * (1 - p) ** (n - k);
    near("mean of the root", sum(range(n + 1).map((k) => P(k) * Math.sqrt(R(k)))), rho ** n, 1e-12);
    ok("the bound", sum(range(n + 1).map((k) => (Math.sqrt(R(k)) >= rho ** (n / 2) ? P(k) : 0))) <= rho ** (n / 2));
  }
}
// The urn: all rows of 6, exactly; the coin by simulation
for (let b = 0; b < 64; b++) {
  let p = 1, w = 1;
  const row = range(6).map((i) => (b >> i) & 1);
  row.forEach((c, i) => ((p *= (c ? w : i + 2 - w) / (i + 2)), (w += c)));
  near("urn", p, 1 / (7 * C(6, sum(row))), 1e-12);
}
for (const make of [X.coin, X.urn]) {
  const l = range(40000).map(() => {
    const m = make(u);
    return m() + m() + m();
  });
  for (let k = 0; k <= 3; k++) near("both machines", l.filter((x) => x === k).length / 40000, 0.25, 0.012);
}

// The staircase
{
  for (const [K, n] of [[2, 50], [5, 400], [10, 3000]]) {
    const tries = 200, off = range(tries).filter(() => X.gap(range(n).map(() => u()).sort((a, b) => a - b)) >= 2 / K).length / tries;
    ok("the whole staircase", off <= Math.min(1, K ** 3 / (2 * n)));
  }
  near("gap", X.gap([0.5]), 0.5, 1e-12);
  near("gap with a trap", X.gap([0.5, 1e6]), 0.5, 1e-12);
}

// Problems
near("70", C(8, 4), 70, 0);
near("17 of 70", (C(4, 3) * 4 + 1) / 70, 17 / 70, 1e-12);
{
  const L = (N) => sum(range(15).map((i) => Math.log((100 - i) / (i + 1)))) + sum(range(45).map((i) => Math.log((N - 100 - i) / (i + 1)))) - sum(range(60).map((i) => Math.log((N - i) / (i + 1))));
  const all = range(1800).map((i) => i + 200), top = Math.max(...all.map(L));
  near("399", L(399), top, 1e-9);
  near("400", L(400), top, 1e-9);
  ok("only these", all.filter((N) => L(N) > top - 1e-7).length === 2);
}
near("0.2", 2 * (0.35 - 0.25), 0.2, 1e-12);
near("0.016", 1 / (2 * Math.sqrt(1000)), 0.016, 5e-4);
near("39.4", [4, 0, 3, 5, 2, 6].reduce((f, x) => (f * (1 + x)) / 2, 1), 39.4, 0.05);
near("11.25", [4, 0, 3, 5, 2].reduce((f, x) => (f * (1 + x)) / 2, 1), 11.25, 1e-9);
{
  const lg = range(40).reduce((s, i) => s + Math.log10((1e6 - i) / (i + 1)), 0);
  ok("10^190", lg > 190);
  ok("as good as never", lg - 780 * Math.log10(2) < -40);
}
console.log(`statistics: ${done} tests, ${bad} wrong`);
if (bad) throw new Error(`${bad} wrong in check.mjs`);
