export const clamp = (v: number, lo: number, hi: number) => Math.min(hi, Math.max(lo, v));

/** With so many decimals and a true minus sign. */
export const dec = (v: number, n = 2) => {
  const t = v.toFixed(n);
  return Number(t) === 0 ? (0).toFixed(n) : t.replace("-", "−");
};

/** Says whether the number is rounded. */
export const about = (v: number, places: number) => (Math.abs(v * 10 ** places - Math.round(v * 10 ** places)) < 1e-9 ? "" : "about ") + dec(v, places);
/** With three decimals. Never says 0 for something that is not. */
export const some = (v: number) => (v > 0 && v < 0.0005 ? "less than 0.001" : about(v, 3));

/** The greatest common divisor, never negative; gcd(0, 0) = 0. */
export const gcd = (a: number, b: number): number => (b ? gcd(b, a % b) : Math.abs(a));
