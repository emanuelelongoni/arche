// Calculating on the clock with n hours, 0 to n − 1.

export const hours = (n: number) => Array.from({ length: n }, (_, i) => i);
export const mod = (a: number, n: number) => ((a % n) + n) % n;
export const gcd = (a: number, b: number): number => (b ? gcd(b, a % b) : Math.abs(a));
export const divisors = (n: number) => hours(n + 1).filter((d) => d && n % d === 0);
/** The hours y with ya = 0. */
export const killers = (n: number, a: number) => hours(n).filter((y) => (y * a) % n === 0);
/** Each value of y ↦ ya, with the hours that are sent to it. */
export const columns = (n: number, a: number) => [...new Set(hours(n).map((y) => (y * a) % n))].map((value) => ({ value, from: hours(n).filter((y) => (y * a) % n === value) }));
/** Zero divisors: hours other than 0 that kill an hour other than 0. */
export const zeroDivisors = (n: number) => hours(n).filter((a) => a && gcd(a, n) > 1);
export const inverse = (n: number, a: number) => hours(n).find((b) => (a * b) % n === 1 % n);
/** The one of the multiples of d, a divisor of n, if they have one. */
export const oneOf = (n: number, d: number) => hours(n / d).map((k) => k * d).find((e) => (e * d) % n === d % n);
export const rootsOfOne = (n: number) => hours(n).filter((x) => (x * x) % n === 1 % n);
/** The prime powers whose product is n. */
export function primePowers(n: number) {
  const out: { p: number; q: number }[] = [];
  for (let p = 2; n > 1; p++) {
    let q = 1;
    while (n % p === 0) [q, n] = [q * p, n / p];
    if (q > 1) out.push({ p, q });
  }
  return out;
}
export const power = (a: number, k: number, n: number) => {
  let r = 1 % n;
  for (let i = 0; i < k; i++) r = (r * a) % n;
  return r;
};
/** The coefficients of (X + 1)ᵏ, with remainders modulo n. */
export const row = (k: number, n: number) => {
  let r = [1 % n];
  for (let i = 0; i < k; i++) r = [...r, 0].map((x, j) => (x + (r[j - 1] ?? 0)) % n);
  return r;
};
/** The first pair of hours for which (a + b)ᵏ is not aᵏ + bᵏ. */
export function failure(n: number, k: number) {
  for (const a of hours(n)) for (const b of hours(n)) if (power((a + b) % n, k, n) !== (power(a, k, n) + power(b, k, n)) % n) return [a, b] as const;
}
