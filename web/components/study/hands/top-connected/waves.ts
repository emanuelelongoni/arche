/** The first `count` places x below a, from the right, at which sin(1/x) = y. */
export const places = (y: number, a: number, count: number) => {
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
