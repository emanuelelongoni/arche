/**
 * Of the places x > 0 at which sin(1/x) = y, the `count` rightmost ones whose computed value is below a, from the right.
 * Rounding can leave out a place that lies just below a. We ask for a >= 1e-6 to be on the safe side: for an extremely
 * small a the number of the turn becomes so large that adding one no longer changes it.
 */
export const places = (y: number, a: number, count: number) => {
  if (!(a >= 1e-6 && Math.abs(y) <= 1)) throw new RangeError("places needs a >= 1e-6 and -1 <= y <= 1");
  const base = Math.asin(y);
  const out: number[] = [];
  for (let n = Math.floor(1 / a / (2 * Math.PI)) - 1; out.length < count + 2; n++) {
    for (const t of base < Math.PI / 2 - 1e-9 && base > -Math.PI / 2 + 1e-9 ? [base, Math.PI - base] : [base]) {
      const angle = t + 2 * Math.PI * n;
      if (angle > 0 && 1 / angle < a) out.push(1 / angle);
    }
  }
  return out.sort((p, q) => q - p).slice(0, count);
};
