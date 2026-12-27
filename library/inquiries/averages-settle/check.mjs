// Tests the mathematics of the pieces, and by numbers what the text says.
import * as X from "./math.js";
let bad = 0, done = 0;
const ok = (what, yes) => (done++, yes || (bad++, console.log("WRONG:", what)));
const near = (what, a, b, e) => ok(`${what}: ${a} for ${b}`, Math.abs(a - b) <= e);
const { range } = X, sum = (l) => l.reduce((a, b) => a + b, 0);
const u = X.dice(7), draws = (n, f) => range(n).map(() => f(u()));

// A longer wait. All orders of the first waits, then the piece's own machine.
const orders = (n) => (n ? orders(n - 1).flatMap((o) => range(n).map((i) => [...o.slice(0, i), n, ...o.slice(i)])) : [[]]);
for (const n of [2, 3, 4, 5, 6]) {
  const all = orders(n);
  near("the first of n is the longest", all.filter((o) => o[0] === n).length / all.length, 1 / n, 1e-12);
  // Records: independent, with the chance 1/k in year k.
  const rec = all.map((o) => o.map((v, i) => +(v === Math.max(...o.slice(0, i + 1)))));
  for (let set = 0; set < 1 << n; set++) {
    const part = range(n).filter((i) => (set >> i) & 1);
    near("records", rec.filter((r) => part.every((i) => r[i])).length / all.length, part.reduce((p, i) => p / (i + 1), 1), 1e-12);
  }
}
{
  const l = draws(400000, X.wait);
  for (const n of [1, 2, 3, 10, 100]) near(`wait >= ${n}`, l.filter((x) => x >= n).length / l.length, 1 / n, 0.004);
  near("die", sum(draws(200000, X.die)) / 200000, 3.5, 0.02);
  near("mean of a report, cut at 50", sum(l.map((x) => Math.min(x, 50))) / l.length, X.harmonic(50), 0.05);
  const h = X.history(() => X.wait(u())).step(1000).step(5000);
  ok("history", h.n === 6000 && Math.abs(h.trace.at(-1)[1] / h.average() - 1) < 0.03);
}

// A width
near("50 of 100", X.heads(100, 50, 0.5), 0.0796, 1e-4);
near("5000 of 10000", X.heads(10000, 5000, 0.5), 0.00798, 1e-5);
near("the bound for 1000", X.promise(1000, 0.5, 0.05), 0.1, 1e-12);
ok("less than 0.2%", X.outside(1000, 0.5, 0.05) < 0.002);
for (const n of [1, 5, 20, 100]) for (const p of [0, 0.1, 0.5, 0.83, 1]) {
  near("weights", sum(range(n + 1).map((k) => X.heads(n, k, p))), 1, 1e-9);
  near("squares", sum(range(n + 1).map((k) => (k - n * p) ** 2 * X.heads(n, k, p))), n * p * (1 - p), 1e-7);
  for (const e of [0.05, 0.1, 0.3]) ok("promise", X.outside(n, p, e) <= X.promise(n, p, e) + 1e-9 && X.promise(n, p, e) <= 1 / (4 * n * e * e) + 1e-12);
}
ok("5556", 1 / (4 * 5556 * 0.0009) <= 0.05 && 1 / (4 * 5555 * 0.0009) > 0.05);
ok("about 1070 people", X.outside(1080, 0.5, 0.03) < 0.051 && X.outside(1000, 0.5, 0.03) > 0.05);
near("ball in 20 dimensions", Math.PI ** 10 / 3628800 / 2 ** 20, 2.5e-8, 1e-9);
near("510 of 1010", 510 / 1010, 0.505, 1e-3);
for (const k of [2, 3, 4, 5]) {
  const odd = (a) => a.toString(2).replace(/0/g, "").length % 2, coins = range(2 ** k - 1).map((i) => i + 1);
  range(2 ** k).forEach((t) => ok("coins from few tosses", sum(coins.map((c) => odd(c & t))) === (t ? 2 ** (k - 1) : 0)));
  for (const a of coins) for (const b of coins) if (a < b) near("pairs", range(2 ** k).filter((t) => odd(a & t) && odd(b & t)).length, 2 ** k / 4, 0);
}

// A curve made of tosses
for (const n of [1, 3, 10, 50]) for (const x of [0, 0.2, 0.5, 0.9, 1]) {
  near("x", X.bernstein((t) => t, n, x), x, 1e-9);
  near("x^2", X.bernstein((t) => t * t, n, x), x * x + (x * (1 - x)) / n, 1e-9);
}
for (const n of [3, 10, 30, 100]) ok("stairs only rise", range(200).every((i) => X.bernstein(X.curves.stairs, n, (i + 1) / 200) >= X.bernstein(X.curves.stairs, n, i / 200) - 1e-12));
near("corner", X.bernstein((x) => Math.abs(x - 0.5), 100, 0.5), 0.0398, 1e-4);
near("ten times better", X.bernstein((x) => Math.abs(x - 0.5), 100, 0.5) / X.bernstein((x) => Math.abs(x - 0.5), 10000, 0.5), 10, 0.05);
for (const f of Object.values(X.curves)) {
  const worst = (n) => Math.max(...range(101).map((i) => Math.abs(X.bernstein(f, n, i / 100) - f(i / 100))));
  ok("the error falls", worst(300) < worst(30) && worst(30) < worst(3) && worst(300) < 0.07);
}

// Records and lamps
near("5.19 records", X.harmonic(100), 5.19, 0.005);
for (const [name, step, chance] of [["1/n", X.next, (n) => 1 / n], ["1/n^2", X.nextSquare, (n) => 1 / n ** 2]]) for (const m of [1, 2, 7]) {
  const l = draws(200000, (v) => step(m, v));
  let dark = 1;
  for (let n = m + 1; n < m + 8; n++) (near(`lamp ${name} from ${m} to ${n}`, l.filter((x) => x === n).length / l.length, dark * chance(n), 0.005), (dark *= 1 - chance(n)));
}
near("dark from m to n", range(20).reduce((p, i) => p * (1 - 1 / (i + 11)), 1), 10 / 30, 1e-12);
{
  // The gates: every share lies in the funnel that the last gate leaves.
  const d = X.tosses(2500, u);
  for (let n = 1; n <= 2500; n++) {
    const k = Math.floor(Math.sqrt(n));
    ok("funnel", Math.abs(d[n] / n) <= Math.abs(d[k * k]) / (k * k) + 2 / k + 1e-12 && Math.abs(d[n] - d[k * k]) <= (n - k * k) / 2);
  }
  ok("missed", X.missed(d, 0.5).every((k) => Math.abs(d[k * k]) / k ** 2 >= 0.5 - 1e-9) && X.missed(d, 0).length === 50);
}
// 2^k with the chance 1/k: probably small, and a jump of 1 each time.
for (let k = 12; k < 40; k++) for (const m of [1, 4, 8]) ok("last m dates", 1 - range(m).reduce((p, i) => p * (1 - 1 / (k - i)), 1) <= m / (k - m + 1) + 1e-12);

// No middle
ok("9%", 1 - Math.exp(-0.1) > 0.095);
for (const n of [1, 2, 10, 1000]) ok("one of n friends", 1 - (1 - 1 / (10 * n)) ** n >= 1 - Math.exp(-0.1));
for (let r = 1; r < 1000; r *= 1.3) ok("pointer far out", (2 / Math.PI) * Math.atan(1 / r) >= 1 / (2 * r) - 1e-12);
{
  // The average of three pointers: the same shares as one pointer, and the means of W^k vanish.
  const l = range(300000).map(() => (X.hit(u()) + X.hit(u()) + X.hit(u())) / 3);
  for (const t of [-3, -1, 0, 0.5, 2, 10]) near(`average of three below ${t}`, l.filter((x) => x < t).length / l.length, 0.5 + Math.atan(t) / Math.PI, 0.004);
  for (const k of [1, 2, 3]) near("W^k", sum(l.map((a) => Math.cos(2 * k * Math.atan(a)))) / l.length, 0, 0.007);
  ok("median", Math.abs(X.median(draws(100001, X.hit))) < 0.03 && X.median([3, 1, 2]) === 2 && X.median([4, 1, 2, 3]) === 2.5);
}

// Cut off
for (const n of [10, 1000]) for (const b of [1, 5, 50, 5000]) {
  const c = X.cut(n, b), p = (k) => 1 / (k * (k + 1)), ks = range(b).map((i) => i + 1), mean = sum(ks.map((k) => k * p(k))), sq = sum(ks.map((k) => k * k * p(k)));
  near("mean of a report", c.mean, mean, 1e-5);
  near("wobble", c.wobble, Math.sqrt((sq - mean ** 2) / n) / mean, 1e-5);
  near("cut off", c.off, 1 - (1 - 1 / (b + 1)) ** n, 1e-9);
  ok("bounds", c.off <= n / b && (c.wobble * c.mean) ** 2 <= b / n + 1e-9);
}
const window = (e) => range(14).map((i) => X.cut(10 ** e, 2 ** (i - 4) * 10 ** e)).filter((c) => c.off < 0.2 && c.wobble < 0.2).length;
ok(`the window opens: ${[3, 6, 12, 100].map(window)}`, window(3) === 0 && window(6) > 0 && window(12) > window(6) && window(100) > window(12));
near("a million friends", Math.log(1e6), 13.8, 0.05);
near("a million million", Math.log(1e12), 27.6, 0.05);
{
  // Medians of the averages of many groups of friends, compared with ln n.
  const n = 20000, l = range(60).map(() => sum(draws(n, X.wait)) / n);
  near("typical average", X.median(l) / Math.log(n), 1, 0.25);
}
for (let m = 1; m < 300; m++) ok("2/m", sum(range(200000 / m | 0).map((i) => 1 / (m + i) ** 2)) <= 2 / m);
for (const a of [2, 1.5, 1.1]) for (const i of [1, 2, 3, 17, 1000]) {
  const s = sum(range(400).map((k) => Math.floor(a ** (k + 1))).filter((n) => n >= i && n < 1e150).map((n) => 1 / n ** 2));
  ok("gates at powers", s <= 4 / (1 - a ** -2) / i ** 2);
}

// Digits
{
  let ones = 0, all = 0;
  for (let j = 0; j < 24; j++) ((all += 2 ** j), (ones += j % 2 ? 0 : 2 ** j), j > 12 && near("swing", ones / all, j % 2 ? 1 / 3 : 2 / 3, 0.001));
}
for (let trial = 0; trial < 300; trial++) {
  let [p, r, q, s] = [0, 1, 1, 0];
  const a = draws(1 + (trial % 6), (v) => Math.min(50, X.wait(v)));
  for (const c of a) [p, r, q, s] = [c * p + r, p, c * q + s, q];
  const t = u() * 0.98 + 0.01, x = a.reduceRight((rest, c) => 1 / (c + rest), t);
  near("x from its quotients", (p + r * t) / (q + s * t), x, 1e-9);
  ok("p, q", Math.abs(r * q - p * s) === 1 && s <= q && s >= 0);
  for (const k of [1, 2, 5, 100]) {
    const at = (z) => (p + r * z) / (q + s * z), part = Math.abs(at(1 / k) - at(0)) / Math.abs(at(1) - at(0));
    near("chance of the next quotient", part, (q + s) / (k * q + s), 1e-4);
    ok("between 1/k and 2/k", (q + s) / (k * q + s) >= 1 / k - 1e-12 && (q + s) / (k * q + s) <= 2 / k + 1e-12);
  }
}
{
  const cube = X.numbers.cube(), pi = X.numbers.pi(), e = X.numbers.e();
  ok("cube root of two", [1, ...cube.slice(0, 11)].join() === "1,3,1,5,1,1,4,1,1,8,1,14" && cube[34] === 534 && cube[570] === 7451);
  ok("pi", pi.slice(0, 5).join() === "7,15,1,292,1");
  const back = (l) => l.slice(0, 40).reduceRight((t, a) => 1 / (a + t), 0);
  near("e", back(e), Math.E - 2, 1e-14);
  near("pi - 3", back(pi), Math.PI - 3, 1e-14);
  near("root", back(X.numbers.root()), Math.SQRT2 - 1, 1e-14);
  near("cube", back(cube), Math.cbrt(2) - 1, 1e-14);
  near("golden", back(Array(60).fill(1)), (Math.sqrt(5) - 1) / 2, 1e-14);
  const l = range(60).flatMap(() => X.numbers.random(u));
  for (const k of [2, 5, 20]) ok("quotients of numbers at random", l.filter((a) => a >= k).length / l.length > 1 / k && l.filter((a) => a >= k).length / l.length < 2 / k);
}

// Your turn
near("stick", Math.exp(sum(draws(400000, Math.log)) / 400000), 1 / Math.E, 0.003);
near("too long", (2 / Math.E) ** 100 / 5e-14, 1, 0.1);
{
  const n = 1 << 20;
  let run = 0, best = 0;
  for (let i = 0; i < n; i++) (run = u() <= 0.5 ? run + 1 : 0) > best && (best = run);
  ok(`longest run ${best}`, best > 14 && best < 32);
  ok("different numbers", new Set(draws(100000, X.wait)).size < 2000);
}
if (bad) throw new Error(`${bad} of ${done} checks wrong`);
console.log(`averages-settle: ${done} checks, all right`);
