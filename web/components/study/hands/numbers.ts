export const clamp = (v: number, lo: number, hi: number) => Math.min(hi, Math.max(lo, v));

/** With so many decimals and a true minus sign. */
export const dec = (v: number, n = 2) => {
  const t = v.toFixed(n);
  return Number(t) === 0 ? (0).toFixed(n) : t.replace("-", "−");
};

/** The greatest common divisor, never negative; gcd(0, 0) = 0. */
export const gcd = (a: number, b: number): number => (b ? gcd(b, a % b) : Math.abs(a));
