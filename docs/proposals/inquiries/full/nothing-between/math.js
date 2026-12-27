// The mathematics of the pieces, without a page.

/** The rulers: the unit of the second one in centimetres, and its denominator if it is a fraction. */
export const units = {
  inch: { name: "Inches", alpha: 2.54, of: [127, 50] },
  seven: { name: "$\\frac{22}7$ cm", alpha: 22 / 7, of: [22, 7] },
  root: { name: "The diagonal", alpha: Math.SQRT2 },
  pi: { name: "The circle", alpha: Math.PI },
};
/** Mark q of the second ruler: the nearest centimetre mark p and the gap, exact for fractions. */
export const mark = (u, q) => {
  if (u.of) {
    const [a, b] = u.of, p = Math.round((q * a) / b);
    return { q, p, gap: (q * a - p * b) / b };
  }
  const p = Math.round(q * u.alpha);
  return { q, p, gap: q * u.alpha - p };
};
/** The next mark after q with a gap smaller than the one given. */
export const nearer = (u, q, gap, most = 200000) => {
  for (let k = q + 1; k <= q + most; k++) if (Math.abs(mark(u, k).gap) < Math.abs(gap) - 1e-12) return mark(u, k);
  return null;
};

/** The corners of a regular n-gon, and the fourth corners A - B + C of the parallelograms on three that follow each other. */
export const polygon = (n, r) => Array.from({ length: n }, (_, i) => [r * Math.sin((2 * Math.PI * i) / n), -r * Math.cos((2 * Math.PI * i) / n)]);
export const inner = (P) => P.map((b, i) => [0, 1].map((k) => P.at(i - 1)[k] - b[k] + P[(i + 1) % P.length][k]));

/** The sums: the denominator after n steps, multiplied by the rest. */
const rest = (s) => (n) => {
  let t = 1, sum = 0;
  for (let k = n + 1; k < n + 200; k++) (t *= s / k), (sum += t);
  // t began at s^(n+1)/(n+1), so the factor s^n is still missing
  return sum * s ** n;
};
export const sums = {
  A: { name: "$A$", steps: 6, value: (n) => { const Q = 2 ** (2 ** (n - 1)); let r = 0; for (let k = 1; k < 7; k++) r += Q ** (1 - 2 ** k); return r; }, den: (n) => 2n ** (2n ** BigInt(n - 1)) },
  B: { name: "$B$", steps: 6, value: () => 1, den: (n) => { let D = 2n; for (let k = 1; k < n; k++) D *= D + 1n; return D; } },
  e: { name: "$e$", steps: 12, value: rest(1), den: (n) => fact(n) },
  e2: { name: "$e^2$", steps: 12, value: rest(2), den: (n) => fact(n) },
  e3: { name: "$e^3$", steps: 12, value: rest(3), den: (n) => fact(n) },
};

export const fact = (n) => { let f = 1n; for (let k = 2n; k <= BigInt(n); k++) f *= k; return f; };
export const choose = (n, k) => fact(n) / fact(k) / fact(n - k);
const lnFact = (n) => { let s = 0; for (let k = 2; k <= n; k++) s += Math.log(k); return s; };
/** Simpson's rule. */
export const area = (f, a, b, N = 2000) => {
  const h = (b - a) / N;
  let s = f(a) + f(b);
  for (let i = 1; i < N; i++) s += (i % 2 ? 4 : 2) * f(a + i * h);
  return (s * h) / 3;
};

/** ln of pi a^n times the integral of the hump against sin(pi x). */
export const lnRefute = (a, n) => Math.log(Math.PI) + n * Math.log(a / 4) - lnFact(n) + Math.log(area((x) => (4 * x * (1 - x)) ** n * Math.sin(Math.PI * x), 0, 1));
/** The j-th derivative of the hump x^n (1-x)^n / n! at 0. */
export const hump = (n, j) => (j < n || j > 2 * n ? 0n : ((j - n) % 2 ? -1n : 1n) * choose(n, j - n) * (fact(j) / fact(n)));
/** The whole number G(0) + G(1) that the area would be if pi^2 were a/b. */
export const whole = (a, b, n) => {
  let s = 0n;
  for (let k = Math.ceil(n / 2); k <= n; k++) s += (k % 2 ? -1n : 1n) * BigInt(a) ** BigInt(n - k) * BigInt(b) ** BigInt(k) * hump(n, 2 * k);
  return 2n * s;
};
export const claims = {
  ten: { name: "$\\pi^2 = 10$", a: 10, b: 1 },
  nine: { name: "$\\pi = 3$", a: 9, b: 1 },
  short: { name: "$\\pi^2 = \\frac{227}{23}$", a: 227, b: 23 },
  seven: { name: "$\\pi = \\frac{22}7$", a: 484, b: 49 },
};
/** The first n for which the area is below 1. */
export const enough = (a) => { let n = 1; while (lnRefute(a, n) >= 0) n++; return n; };

/** The first digits of sqrt(2) after the point. */
export const digits = (N) => {
  const x = 2n * 10n ** BigInt(2 * N);
  let r = 10n ** BigInt(N) * 2n;
  for (;;) { const s = (r + x / r) / 2n; if (s >= r) break; r = s; }
  return String(r).slice(1);
};
/** The block to which a place belongs: 1, then 2 to 5, then 6 to 23, ... */
export const block = (place) => { let k = 1, f = 1; while (f * (k + 1) <= place) f *= ++k; return k; };

/** F(0), F(1), F(2) for x^(p-1) (x-1)^p (x-2)^p / (p-1)!, exactly. */
export const hermite = (p) => {
  let c = [1n];
  const times = (k) => { const d = Array(c.length + 1).fill(0n); c.forEach((v, i) => ((d[i + 1] += v), (d[i] -= BigInt(k) * v))); c = d; };
  for (let i = 0; i < p - 1; i++) times(0);
  for (let i = 0; i < p; i++) times(1), times(2);
  const F = [0n, 0n, 0n];
  while (c.length) {
    for (let k = 0; k < 3; k++) F[k] += c.reduceRight((s, v) => s * BigInt(k) + v, 0n);
    c = c.slice(1).map((v, i) => v * BigInt(i + 1));
  }
  return F.map((v) => v / fact(p - 1));
};
/** e^k F(0) - F(k), from the integral, because the difference of the two large numbers would lose all digits. */
export const error = (p, k) => Math.exp(k) * area((x) => (x ** (p - 1) * ((x - 1) * (x - 2)) ** p * Math.exp(-x)) / Number(fact(p - 1)), 0, k, 4000);

const gcd = (a, b) => (b ? gcd(b, a % b) : a);
export const lcm = (n) => { let d = 1n; for (let k = 2n; k <= BigInt(n); k++) d = (d / gcd(d, k)) * k; return d; };
export const ln = (x) => { const s = String(x); return Math.log(+s.slice(0, 15)) + Math.max(0, s.length - 15) * Math.LN10; };
const m = 3 - 2 * Math.SQRT2;
/** The two attempts on ln 2: the price and ln of the area. */
export const attempts = {
  hump: { name: "The hump", price: (n) => lcm(2 * n), lnArea: (n) => -n * Math.log(4) + Math.log(area((x) => (4 * x * (1 - x)) ** n / (1 + x), 0, 1)) },
  legendre: { name: "Its $n$-th derivative", price: (n) => lcm(n), lnArea: (n) => n * Math.log(m) + Math.log(area((x) => ((x * (1 - x)) / (1 + x) / m) ** n / (1 + x), 0, 1)) },
};
