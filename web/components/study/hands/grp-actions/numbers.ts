// What a few numbers allow about a subgroup and its cosets.

export const factorial = (n: number): number => (n < 2 ? 1 : n * factorial(n - 1));
export const divisors = (n: number) => Array.from({ length: n }, (_, i) => i + 1).filter((d) => n % d === 0);
/** The indices that the core of a subgroup of index n may have in a group of the given order, as far as counting says. */
export const coreIndices = (order: number, n: number) => divisors(order).filter((d) => d % n === 0 && factorial(n) % d === 0);
/** The sizes that an orbit of a subgroup of order h on its n − 1 other cosets may have. */
export const orbitSizes = (h: number, n: number) => divisors(h).filter((d) => d < n);
export const smallestPrime = (n: number) => divisors(n)[1];
export const isPrime = (n: number) => n > 1 && smallestPrime(n) === n;

/** The ways to write 1 as a sum of k fractions 1/m, the largest fraction first. */
export function unitSums(k: number, top = 1, below = 1, from = 1): number[][] {
  if (k === 1) return top === 1 ? (below >= from ? [[below]] : []) : below % top === 0 && below / top >= from ? [[below / top]] : [];
  return nextOnes(k, top, below, from).flatMap((m) => unitSums(k - 1, top * m - below, below * m, m).map((s) => [m, ...s]));
}
/** The denominators that may come next, if k fractions with the sum top/below are still to be found and none is larger than 1/from. */
export function nextOnes(k: number, top: number, below: number, from: number): number[] {
  const out: number[] = [];
  for (let m = Math.max(from, 1); m * top <= k * below; m++) if (k === 1 ? m * top === below : m * top > below) out.push(m);
  return out;
}

/** Where the turns of a ring of n places by j places lead: the cycles. */
export function turned(n: number, j: number): number[][] {
  const seen = new Set<number>();
  const out: number[][] = [];
  for (let i = 0; i < n; i++) {
    if (seen.has(i)) continue;
    const c = [];
    for (let x = i; !seen.has(x); x = (x + j) % n) {
      seen.add(x);
      c.push(x);
    }
    out.push(c);
  }
  return out;
}
/** The number of cycles of the reflection of a ring of n places that exchanges i and −i + a. */
export const mirrored = (n: number, a: number) => {
  let stay = 0;
  for (let i = 0; i < n; i++) if ((2 * i - a + n) % n === 0) stay++;
  return stay + (n - stay) / 2;
};
export const necklaces = (n: number, k: number) => Array.from({ length: n }, (_, j) => k ** turned(n, j).length).reduce((a, b) => a + b, 0) / n;
export const bracelets = (n: number, k: number) => (n * necklaces(n, k) + Array.from({ length: n }, (_, a) => k ** mirrored(n, a)).reduce((a, b) => a + b, 0)) / (2 * n);
export const gcd = (a: number, b: number): number => (b ? gcd(b, a % b) : a);
export const choose = (n: number, k: number): number => (k < 0 || k > n ? 0 : k === 0 ? 1 : (choose(n - 1, k - 1) * n) / k);
/** The prime of which n > 1 is a power, or 0. */
export function primeOf(n: number) {
  if (n < 2) return 0;
  const p = smallestPrime(n);
  while (n % p === 0) n /= p;
  return n === 1 ? p : 0;
}
