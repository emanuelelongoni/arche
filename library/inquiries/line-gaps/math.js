// The mathematics of the pieces, without a page.

/** The fraction with the smallest denominator strictly between two bounds that are fractions [p, q] or null, exactly, and among whole numbers the one nearest to 0. As [p, q]. */
export function between(l, u) {
  if (!l && !u) return [0, 1];
  if (!u) return [Math.max(0, Math.floor(l[0] / l[1]) + 1), 1];
  if (!l) return [Math.min(0, Math.ceil(u[0] / u[1]) - 1), 1];
  if (l[0] < 0 && u[0] > 0) return [0, 1];
  if (u[0] <= 0) {
    const [p, q] = between([-u[0], u[1]], [-l[0], l[1]]);
    return [-p || 0, q];
  }
  const n = Math.floor(l[0] / l[1]);
  if ((n + 1) * u[1] < u[0]) return [n + 1, 1];
  const top = [u[1], u[0] - n * u[1]], rest = l[0] - n * l[1];
  const [p, q] = between(top, rest ? [l[1], rest] : null);
  return [n * p + q, p];
}
export const less = (a, b) => a[0] * b[1] < b[0] * a[1];

/** The four players: what they say to p/q. 1 is "higher", -1 is "lower", 0 is "that is it". */
export const players = {
  ada: (p, q) => Math.sign(17 * q - 12 * p),
  bo: (p, q) => (p < 0 || p * p < 2 * q * q ? 1 : -1),
  cem: (p) => (p <= 0 ? 1 : -1),
  dana: () => 1,
};

/** Runners: c·x^k + d, for x ≥ 1. */
export const runners = {
  thousand: { tex: "1000", f: () => 1000 },
  x: { tex: "x", f: (x) => x },
  less: { tex: "x - 1000", f: (x) => x - 1000 },
  many: { tex: "1000x", f: (x) => 1000 * x },
  slow: { tex: "\\frac{x^2}{1000}", f: (x) => (x * x) / 1000 },
  half: { tex: "\\frac x2", f: (x) => x / 2 },
  small: { tex: "\\frac{1000}x", f: (x) => 1000 / x },
};
/** Who is larger in the end, and from which power of ten on that is seen for good: tested on a fine grid, checked against the degrees in check.mjs. */
export function finally_(a, b) {
  const far = 1e12, s = Math.sign(runners[a].f(far) - runners[b].f(far));
  let from = 0;
  for (let e = 0; e <= 9; e += 0.01) if (Math.sign(runners[a].f(10 ** e) - runners[b].f(10 ** e)) !== s) from = e + 0.01;
  return [s, from];
}

/** The fence from 0 to 2. How far a point promises one colour, to both sides. */
export const R2 = Math.SQRT2;
export const reach = (x) => (Math.abs(x - R2) < 1e-12 ? 0.12 : 0.5 * Math.abs(x - R2));

/** The list 1/2, 1/3, 2/3, 1/4, 3/4, …: the place of p/q in it. */
const gcd = (a, b) => (b ? gcd(b, a % b) : a);
export const listed = (n) => {
  const out = [];
  for (let q = 2; out.length < n; q++) for (let p = 1; p < q && out.length < n; p++) if (gcd(p, q) === 1) out.push([p, q]);
  return out;
};
/** The first fraction of that list strictly between a and b, 0 ≤ a < b ≤ 1. The number a counts in units of 10^-8, and b is a fraction [p, q]. No two fractions with the smallest denominator lie in it, so it is the simplest one. */
export const UNIT = 1e8;
export const firstFree = (a, b) => between([a, UNIT], b);

/** Halves of halves: the one with the smallest denominator strictly between a and b, 0 ≤ a < b ≤ 1. */
export function dyadic(a, b) {
  for (let q = 2; ; q *= 2) {
    const p = Math.floor(a * q) + 1;
    if (p < b * q) return [p, q];
  }
}
export const dyadics = (n) => {
  const out = [];
  for (let q = 2; out.length < n; q *= 2) for (let p = 1; p < q && out.length < n; p += 2) out.push([p, q]);
  return out;
};

/** Inside the stretch where 5^n x runs from k + 1/4 to k + 3/4: the whole numbers j such that 5^(n+1) x runs through all of j + 1/4 … j + 3/4 there. */
export const next = (k) => (k === null ? [0, 1, 2, 3, 4] : [5 * k + 1, 5 * k + 2, 5 * k + 3]);

/** The eight programs, and the number of steps after which each one stops (null: it has not stopped within a very long time). */
export const programs = [
  ["an odd number that is the sum of its smaller divisors", null],
  ["a whole number $n \\ge 1$ such that $n^2 + n + 41$ is not a prime", 40],
  ["the $1$ on the way from $27$, by halving, or tripling and adding $1$", 111],
  ["an even number above $2$ that is not a sum of two primes", null],
  ["whole numbers $p, q \\ge 1$ with $p^2 = 2q^2$", null],
  ["a number above $6$ that is the sum of its smaller divisors", 22],
  ["a square one step after a cube, both above $1$", 1],
  ["a number that is a sum of two positive cubes in two ways", 1729],
];
export const running = (steps) => programs.map(([, n]) => n === null || n > steps);
export const total = (steps) => programs.reduce((s, [, n], i) => s + (n !== null && n <= steps ? 2 ** -(i + 1) : 0), 0);
