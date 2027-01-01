const gcd = (a: number, b: number): number => (b ? gcd(b, a % b) : a);
/** An angle of k/n of the circle has the same cosine as −k/n. The one of the two that lies in the upper half. */
export const upper = (k: number, n: number) => Math.min(k % n, n - (k % n));
/** The multiples of 1/n of a circle that one meets from 1/n on by doubling, until one of them has been there before. */
export function walk(n: number) {
  const seen = [upper(1, n)];
  for (let k = upper(2, n); !seen.includes(k); k = upper(2 * k, n)) seen.push(k);
  return { seen, back: upper(2 * seen.at(-1)!, n) };
}
/** The k for which 2cos(k·360°/n) is a root of the same minimal polynomial as 2cos(360°/n). */
export const partners = (n: number) => Array.from({ length: Math.floor(n / 2) + 1 }, (_, k) => k).filter((k) => gcd(k, n) === 1);
