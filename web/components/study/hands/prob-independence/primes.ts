const prime = (n: number) => {
  for (let d = 2; d * d <= n; d++) if (n % d === 0) return false;
  return n > 1;
};
/** How many of 1, ..., N are divisible by 2, by q, and by both. */
export function list(N: number, q: number) {
  const [a, b, both] = [Math.floor(N / 2), Math.floor(N / q), Math.floor(N / (2 * q))];
  return { a, b, both, free: both * N === a * b };
}
/** The odd primes up to N that know something of 2. */
export const clash = (N: number) => Array.from({ length: Math.max(0, N - 2) }, (_, i) => i + 3).filter((q) => prime(q) && !list(N, q).free);
