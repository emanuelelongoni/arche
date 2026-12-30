/** The line covered by x < 1, 0 < x < 3 and x > 2: how deep x lies in each set, at most 1. */
export const depths = (x: number): number[] => [1 - x, Math.min(x, 3 - x), x - 2].map((v) => Math.min(1, Math.max(0, v)));
/** The weights, either the depths divided by their sum, or first cut down by half of the greatest. */
export const shares = (x: number, cut: boolean): number[] => {
  const a = depths(x);
  const half = cut ? Math.max(...a) / 2 : 0;
  const b = a.map((v) => Math.max(0, v - half));
  const s = b.reduce((p, q) => p + q, 0);
  return b.map((v) => v / s);
};
/** The average of the choices 0, 1/x and 0. */
export const mean = (x: number, cut: boolean): number => (x > 0 && x < 3 ? shares(x, cut)[1] / x : 0);
