// The sizes of a fraction at the primes, for the tools about places. No React here.

export const PRIMES = [2, 3, 5, 7];
export const factors = (n: number) => {
  const out: { p: number; e: number }[] = [];
  for (let p = 2; p * p <= n; p++) {
    let e = 0;
    while (n % p === 0) [n, e] = [n / p, e + 1];
    if (e) out.push({ p, e });
  }
  if (n > 1) out.push({ p: n, e: 1 });
  return out;
};
/** For each prime at which a/b has not the size 1: the exponent of p in a/b. In rising order. */
export function exponents(a: number, b: number) {
  const e = new Map<number, number>();
  for (const f of factors(a)) e.set(f.p, f.e);
  for (const f of factors(b)) e.set(f.p, (e.get(f.p) ?? 0) - f.e);
  return [...e].map(([p, v]) => ({ p, v })).filter((x) => x.v).sort((x, y) => x.p - y.p);
}
export function times(n: bigint, p: number) {
  if (!n) return Infinity;
  let v = 0;
  while (n % BigInt(p) === 0n) [n, v] = [n / BigInt(p), v + 1];
  return v;
}
/** x = c^n / (1 + c^n) for c = the product of the powers p^e of 2, 3, 5, 7: numerator and denominator, coprime. */
export function lever(e: number[], n: number) {
  const part = (s: 1 | -1) => PRIMES.reduce((v, p, i) => v * BigInt(p) ** BigInt(Math.max(0, s * e[i]) * n), 1n);
  const [a, b] = [part(1), part(-1)];
  return { a, b: a + b, rest: b };
}
