/* Units modulo n, their orders, and what two of them make together. */
import { gcd } from "../numbers.ts";

export const lcm = (a: number, b: number) => (a / gcd(a, b)) * b;
export const mod = (a: number, n: number) => ((a % n) + n) % n;

/** The remainders modulo n without a common divisor with n, in order. For n = 1 this is 0 alone. */
export const units = (n: number) => Array.from({ length: n }, (_, a) => a).filter((a) => gcd(a, n) === 1);

/** a to the power k modulo n, for k at least 0. */
export const power = (a: number, k: number, n: number) => {
  let r = 1 % n;
  for (let i = 0; i < k; i++) r = (r * a) % n;
  return r;
};

/** The powers 1, a, a², … modulo n, until 1 comes back. Their number is the order of a. */
export function powers(a: number, n: number) {
  const out = [1 % n];
  for (let x = a % n; x !== 1 % n; x = (x * a) % n) out.push(x);
  return out;
}
export const order = (a: number, n: number) => powers(a, n).length;
export const exponent = (n: number) => units(n).reduce((e, a) => lcm(e, order(a, n)), 1);

/** The primes of n with their exponents. */
export function primes(n: number) {
  const out: [number, number][] = [];
  for (let p = 2; n > 1; p++) {
    let k = 0;
    while (n % p === 0) [n, k] = [n / p, k + 1];
    if (k) out.push([p, k]);
  }
  return out;
}
/** How often p divides n. */
export const times = (n: number, p: number) => primes(n).find(([q]) => q === p)?.[1] ?? 0;

/** Exponents k, l such that a^k b^l has the least common multiple of the two orders as its order: at each prime the higher power is kept, and a wins a tie. */
export function trade(m: number, n: number) {
  const rows = primes(lcm(m, n)).map(([p]) => ({ p, i: times(m, p), j: times(n, p) }));
  const keep = (mine: (r: (typeof rows)[number]) => boolean, of: (r: (typeof rows)[number]) => number) => rows.filter(mine).reduce((x, r) => x * r.p ** of(r), 1);
  return { rows, k: m / keep((r) => r.i >= r.j, (r) => r.i), l: n / keep((r) => r.j > r.i, (r) => r.j) };
}

/** The first power of x that is a power of u, as x^d = u^k, and all powers w of u with w^d = x^d. */
export function meeting(u: number, x: number, n: number) {
  const of = powers(u, n);
  let d = 1;
  let y = x % n;
  while (!of.includes(y)) [d, y] = [d + 1, (y * x) % n];
  return { d, k: of.indexOf(y), at: y, roots: of.filter((w) => power(w, d, n) === y) };
}
export const inverse = (a: number, n: number) => units(n).find((b) => (a * b) % n === 1 % n)!;
