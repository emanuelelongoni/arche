// Rules that look at the order of an element before they answer with a power of it.
export interface Sly {
  /** The exponents for elements of infinite, of even and of odd order. */
  never: number;
  even: number;
  odd: number;
}
/** The exponent for an element of this order; 0 stands for infinite order. */
export const exponent = (r: Sly, order: number) => (order === 0 ? r.never : order % 2 ? r.odd : r.even);
export const mod = (a: number, n: number) => (n ? ((a % n) + n) % n : a);
/** An order k, and a divisor j of it, such that the homomorphism with 1 ↦ 1 from ℤ (k = 0) or ℤ/k to ℤ/j refutes the rule; null if there is none. */
export function caught(r: Sly, bound = 40): { k: number; j: number; says: number; should: number } | null {
  for (let k = 0; k <= bound; k++)
    for (let j = 1; j <= bound; j++) {
      if (k % j) continue;
      const [says, should] = [mod(exponent(r, j), j), mod(exponent(r, k), j)];
      if (says !== should) return { k, j, says, should };
    }
  return null;
}
/** What the rule answers for each element of ℤ/n. */
export const answers = (r: Sly) => [2, 3, 4, 5].map((n) => ({ n, all: Array.from({ length: n }, (_, x) => mod(x * exponent(r, n / gcd(x, n)), n)) }));
const gcd = (a: number, b: number): number => (b ? gcd(b, a % b) : a);
