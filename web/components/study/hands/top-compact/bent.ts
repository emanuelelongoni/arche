/** The two solutions of e x² − x + 1 = 0 for e ≤ 1/4. For e = 0 the second one is the new point, written as Infinity. */
export const roots = (e: number): [number, number] => {
  const q = (1 + Math.sqrt(Math.max(0, 1 - 4 * e))) / 2;
  return [1 / q, e === 0 ? Infinity : q / e];
};
/** The place on a circle of diameter 1 that touches the line at 0: how far to the right, and how high. The top is (0, 1). A number x is seen from the top; `unit` is the length of 1. */
export const bent = (x: number, unit: number): [number, number] => {
  if (!Number.isFinite(x)) return [0, 1];
  const u = x * unit;
  return [u / (1 + u * u), (u * u) / (1 + u * u)];
};
