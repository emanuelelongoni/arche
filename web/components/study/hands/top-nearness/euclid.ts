/** The prime divisors of n > 1, each as often as it divides n. */
export function factors(n: number) {
  const out: number[] = [];
  for (let p = 2; p * p <= n; p++) for (; n % p === 0; n /= p) out.push(p);
  return n > 1 ? [...out, n] : out;
}
