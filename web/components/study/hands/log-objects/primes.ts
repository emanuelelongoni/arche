/** The least divisor of n that is larger than 1, for n > 1. */
export function least(n: number) {
  if (n % 2 === 0) return 2;
  for (let d = 3; d * d <= n; d += 2) if (n % d === 0) return d;
  return n;
}
/** 1 · 2 ⋯ n + 1, exact up to n = 18. */
export const euclid = (n: number) => Array.from({ length: n }, (_, i) => i + 1).reduce((a, b) => a * b, 1) + 1;
export function next(n: number) {
  let p = n + 1;
  while (p < 2 || least(p) !== p) p++;
  return p;
}
