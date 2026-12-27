export const clamp = (v: number, lo: number, hi: number) => Math.min(hi, Math.max(lo, v));

/** With so many decimals and a true minus sign. */
export const dec = (v: number, n = 2) => {
  const t = v.toFixed(n);
  return Number(t) === 0 ? (0).toFixed(n) : t.replace("-", "−");
};
