/** The mean with the exponent r of positive numbers, all with the same weight. */
export function mean(xs: number[], r: number) {
  const n = xs.length;
  if (r === 0) return Math.exp(xs.reduce((s, x) => s + Math.log(x), 0) / n);
  // Divided by the number that decides, so that no power becomes too large.
  const by = r > 0 ? Math.max(...xs) : Math.min(...xs);
  return by * (xs.reduce((s, x) => s + (x / by) ** r, 0) / n) ** (1 / r);
}

/** A number with at most so many decimals, and whether it had to be rounded. */
export function rounded(v: number, n = 2) {
  const t = Number(v.toFixed(n));
  return { text: String(t).replace("-", "−"), exact: Math.abs(t - v) < 1e-9 };
}
/** The same with "about" before it if it is rounded. */
export const told = (v: number, n = 2) => {
  const { text, exact } = rounded(v, n);
  return exact ? text : `about ${text}`;
};
