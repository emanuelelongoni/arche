// Tests the mathematics of the pieces, and by numbers what the text says.
import * as X from "./math.js";
let bad = 0, done = 0;
const ok = (what, yes) => (done++, yes || (bad++, console.log("WRONG:", what)));
const near = (what, a, b, e = 1e-9) => ok(`${what}: ${a} for ${b}`, Math.abs(a - b) <= e);
const { range, sum } = X, u = X.dice(23);

// The three forecasters
near("21 days of rain", sum(X.rain), 21);
for (const [q, n, r] of [...X.promises(X.forecasters.first, X.rain), ...X.promises(X.forecasters.second, X.rain)]) near("a promise kept", r / n, q);
ok("the third one", JSON.stringify(X.promises(X.forecasters.third, X.rain)) === "[[0,50,5],[1,20,16]]");
for (const q of Object.values(X.forecasters)) {
  const groups = X.promises(q, X.rain), all = sum(q.map((v, i) => (X.rain[i] - v) ** 2));
  near("the sum of the charges", all, sum(groups.map(([v, n, r]) => n * (v - r / n) ** 2 + (r * (n - r)) / n)));
}

// Charges
for (const p of [0.05, 0.3, 0.5, 0.7, 0.95]) {
  const qs = range(99).map((i) => (i + 1) / 100);
  for (const rule of ["square", "log"]) near(`${rule} is honest`, qs.reduce((a, q) => (X.meanCharge(rule, p, q) < X.meanCharge(rule, p, a) ? q : a)), p, 1e-9);
  for (const q of qs) near("square", X.meanCharge("square", p, q), (q - p) ** 2 + p * (1 - p));
}
near("distance", X.meanCharge("distance", 0.7, 1), 0.3);
for (const x of [0, 1]) for (const q of [0.1, 0.45, 0.8]) {
  const n = 100000, s = sum(range(n).map((i) => (i + 0.5) / n).map((c) => (c < q ? c : x))) / n;
  near("umbrellas", s, 0.5 * (x - q) ** 2 + x / 2, 1e-4);
}

// Signs
near("alarm", X.after(0.001, 0.9, 0.05), 90 / 5085);
ok("less than 2%", 90 / 5085 < 0.02 && 90 / 5085 / 0.001 > 17.5 && 90 / 5085 / 0.001 < 18);
near("1 : 55", 999 / 18, 55.5, 0.01);
near("1 : 9500", 999 * 9.5, 9490, 1);
near("a fourth", X.S(Math.log(324 / 999)), 0.25, 0.006);
for (const x of [-2, 0.3, 4]) near("bells", Math.log(Math.exp(-((x - 3) ** 2) / 2) / Math.exp(-((x - 1) ** 2) / 2)), (3 - 1) * x + (1 - 9) / 2);

// The study
{
  const t = [[60, 40], [20, 80]], m = X.measures(t), c = X.measures(X.COUNTRY);
  near("odds 6", m.odds, 6);
  near("chances 2.25", m.chances, 2.25);
  near("75%", m.withDust, 0.75);
  near("country", c.odds, 6, 0.002);
  near("country, chances", c.chances, 6, 1e-9);
  near("one in ten thousand", 100 / sum(X.COUNTRY.flat()), 1e-4);
  for (const h of [10, 100, 5000]) near("survives", X.measures(X.study(X.COUNTRY, 0.4, h)).odds, c.odds, 1e-9);
  near("twice", X.measures(X.study(X.COUNTRY, 1, 100, 2)).odds, 2 * c.odds, 1e-9);
  near("common illness", 0.9 / 0.1 / (0.6 / 0.4), 6);
}
ok("stones", 81 / 87 > 234 / 270 && 192 / 263 > 55 / 80 && 81 + 192 === 273 && 87 + 263 === 350 && 234 + 55 === 289 && 270 + 80 === 350);
ok("stones in percent", [81 / 87, 234 / 270, 192 / 263, 55 / 80, 273 / 350, 289 / 350].map((v) => Math.round(100 * v)).join() === "93,87,73,69,78,83");
near("collapse", 0.7 / 0.3 / (0.3 / 0.7), 49 / 9);

// The curve: a best one exists exactly if there is no cut, tried on all answers of eight and of five pupils
for (const n of [5, 8]) {
  const x = range(n).map((i) => i + 1);
  for (let k = 0; k < 2 ** n; k++) {
    const y = x.map((_, i) => (k >> i) & 1), top = X.best(x, y);
    // a direction (u, v) as in the law, looked for among all cuts at and between the places
    const dirs = range(2 * n + 3).flatMap((i) => [[-i / 2, 1], [i / 2, -1]]).concat([[1, 0], [-1, 0]]);
    ok("cut", X.cut(x, y) === dirs.some(([a, b]) => x.every((v, i) => (y[i] ? a + b * v >= 0 : a + b * v <= 0))));
    if (!top) continue;
    const [a, b] = top, p = x.map((v) => X.S(a + b * v));
    near("expected passes", sum(p), sum(y), 1e-6);
    near("expected hours", sum(p.map((v, i) => v * x[i])), sum(y.map((v, i) => v * x[i])), 1e-6);
    for (const [c, d] of [[0.01, 0], [0, 0.01], [-0.02, 0.005], [0.03, -0.007]]) ok("nothing better near by", X.logChance(x, y, a + c, b + d) <= X.logChance(x, y, a, b) + 1e-9);
  }
}

// One hill
{
  const top = (f, l) => l.reduce((a, v) => (f(v) > f(a) ? v : a)), grid = range(9999).map((i) => (i + 1) / 1000);
  near("coin", top((p) => 7 * Math.log(p) + 3 * Math.log(1 - p), range(999).map((i) => (i + 1) / 1000)), 0.7);
  near("telephone", top((m) => 8 * Math.log(m) - 4 * m, grid), 2);
  near("lamps", top((m) => -3 * Math.log(m) - 12 / m, grid), 4);
  near("lamps that burn", top((m) => -2 * Math.log(m) - 16 / m, grid), 8);
}
for (const t of [-1.3, 0, 0.6]) {
  const e = 1e-4;
  near("slope is the mean", (X.lnZ(t + e) - X.lnZ(t - e)) / (2 * e), X.mean(t), 1e-6);
  near("bend is the variance", (X.lnZ(t + e) - 2 * X.lnZ(t) + X.lnZ(t - e)) / e ** 2, sum(X.faces(t).map((p, i) => p * (i + 1 - X.mean(t)) ** 2)), 1e-4);
}
for (const m of [2, 3.5, 4.5]) near("the best parameter", X.mean(X.parameter(m)), m, 1e-9);

// Players: all 1024 tournaments of five
{
  const games = range(5).flatMap((i) => range(i).map((j) => [j, i]));
  let none = 0;
  for (let k = 0; k < 1024; k++) {
    const won = range(5).map(() => range(5).map(() => 0));
    games.forEach(([i, j], g) => ((k >> g) & 1 ? (won[i][j] = 1) : (won[j][i] = 1)));
    const W = won.map(sum), all = range(30).map((m) => range(5).filter((i) => ((m + 1) >> i) & 1)), group = all.some((g) => g.every((i) => range(5).every((j) => g.includes(j) || !won[j][i])));
    ok("unbeaten group", !!X.unbeaten(won) === group);
    const r = X.strengths(won);
    if (!r) {
      none++;
      continue;
    }
    range(5).forEach((i) => near("expected wins", sum(range(5).map((j) => (j === i ? 0 : r[i] / (r[i] + r[j])))), W[i], 1e-6));
    range(5).forEach((i) => range(5).forEach((j) => ok("order", W[i] > W[j] ? r[i] > r[j] : W[i] === W[j] ? Math.abs(r[i] - r[j]) < 1e-6 : r[i] < r[j])));
  }
  ok("some have none, some have", none > 0 && none < 1024);
}
near("chess", 1 / (1 + 10 ** -0.5), 0.76, 0.001);
{
  const D = [[2, 4, 9], [1, 6, 8], [3, 5, 7]], beats = (a, b) => a.reduce((n, x) => n + b.filter((y) => x > y).length, 0);
  ok("three dice", [0, 1, 2].every((i) => beats(D[i], D[(i + 1) % 3]) === 5));
}
{
  const won = [[0, 2, 0, 0], [1, 0, 3, 0], [0, 1, 0, 1], [0, 0, 2, 0]], r = X.strengths(won);
  near("chain", r[0] / r[3], 3, 1e-6);
  near("chain", r[1] / r[2], 3, 1e-6);
}

// The forecaster who knows nothing
for (const [name, weather] of [["spite", (p) => X.spite(p)], ["alternating", (_, t) => t % 2], ["random", () => +(u() < 0.37)], ["months", (_, t) => +(Math.floor(t / 30) % 2 === 0)], ["against the likelier", (p) => +((p.at(-1)[1] > 0.5 ? p.at(-1)[0] : p[0][0]) < 5)]]) {
  let square = 0, off = 0;
  const T = 2000, tries = 60;
  for (let k = 0; k < tries; k++) {
    const b = X.books();
    for (let t = 0; t < T; t++) X.day(b, X.coin(b), weather(X.coin(b), t), u);
    square += sum(range(X.N + 1).map((i) => X.account(b, i) ** 2)) / tries;
    off += X.miss(b) / tries;
  }
  ok(`${name}: squares`, square <= (Math.sqrt(T) + T / X.N) ** 2);
  ok(`${name}: ${off}`, off <= Math.sqrt(X.N + 1) * (1 / Math.sqrt(T) + 1 / X.N) && off < 0.1);
}
{
  const b = X.books();
  for (let t = 0; t < 1000; t++) X.day(b, X.noCoin(b), X.spite(X.noCoin(b)), u);
  ok("without a coin", X.miss(b) >= 0.5 - 1e-9);
}
for (let t = 0; t < 3000; t++) for (const N of [1, 5, 40]) ok("the step", ((m) => m * m + 1 + (Math.SQRT2 / N) * m)(Math.sqrt(t) + t / N) <= (Math.sqrt(t + 1) + (t + 1) / N) ** 2 + 1e-7);
near("two voices", 49 / 58, 0.84, 0.006);
console.log(`chance-as-answer: ${done} tests, ${bad} wrong`);
if (bad) throw new Error(`${bad} wrong in check.mjs`);
