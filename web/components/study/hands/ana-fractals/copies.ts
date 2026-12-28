// The set that consists of copies of itself with the given ratios, from left to right in a stick of length 1, with equal room between them.

/** The number s for which the ratios to the power s add up to 1. */
export function exponent(r: readonly number[]) {
  let [lo, hi] = [0, 20];
  for (let i = 0; i < 80; i++) {
    const s = (lo + hi) / 2;
    if (r.reduce((a, x) => a + x ** s, 0) > 1) lo = s;
    else hi = s;
  }
  return (lo + hi) / 2;
}
/** Where the copies begin. */
export function starts(r: readonly number[]) {
  const room = (1 - r.reduce((a, x) => a + x, 0)) / (r.length - 1);
  return r.map((_, i) => r.slice(0, i).reduce((a, x) => a + x + room, 0));
}
/** The pieces after n steps, as [from, length]. */
export function pieces(r: readonly number[], n: number): [number, number][] {
  if (!n) return [[0, 1]];
  const at = starts(r);
  return r.flatMap((x, i) => pieces(r, n - 1).map(([a, l]): [number, number] => [at[i] + x * a, x * l]));
}
