export const clamp = (v: number, lo: number, hi: number) => Math.min(hi, Math.max(lo, v));

/** With so many decimals and a true minus sign. */
export const dec = (v: number, n = 2) => {
  const t = v.toFixed(n);
  return Number(t) === 0 ? (0).toFixed(n) : t.replace("-", "−");
};

/** Says whether the number is rounded. (Up to 1e-9 of the last place, against errors of the calculation.) */
export const about = (v: number, places: number) => (Math.abs(v * 10 ** places - Math.round(v * 10 ** places)) < 1e-9 ? "" : "about ") + dec(v, places);
/** For distances and other numbers that are not negative, with so many decimals. Never says 0 for something positive. */
export const some = (v: number, places = 3) => (v > 0 && v < 0.5 / 10 ** places ? `less than ${dec(10 ** -places, places)}` : about(v, places));

/** The greatest common divisor, never negative; gcd(0, 0) = 0. */
export const gcd = (a: number, b: number): number => (b ? gcd(b, a % b) : Math.abs(a));
