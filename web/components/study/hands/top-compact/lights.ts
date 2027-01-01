/** Four conditions on a parameter a and an unknown x. Each a ≠ … is given by its solutions: a = value(x) for x ≠ 0. */
export type Condition = "inverse" | "square" | "inverse square" | "quadratic";
/** The one parameter for which x is a solution, or null if there is none. */
export const value = (c: Condition, x: number) => (c === "square" ? x * x : x === 0 ? null : c === "inverse" ? 1 / x : c === "inverse square" ? 1 / (x * x) : -(1 + x) / (x * x));
/** All real solutions x for the parameter a. */
export const solutions = (c: Condition, a: number): number[] => {
  if (c === "inverse") return a ? [1 / a] : [];
  if (c === "square") return a > 0 ? [-Math.sqrt(a), Math.sqrt(a)] : a === 0 ? [0] : [];
  if (c === "inverse square") return a > 0 ? [-1 / Math.sqrt(a), 1 / Math.sqrt(a)] : [];
  if (a === 0) return [-1];
  const d = 1 - 4 * a;
  if (d < 0) return [];
  // The first root is written so that it does not lose digits for a near 0.
  const q = -(1 + Math.sqrt(d)) / 2;
  return d === 0 ? [-2] : [q / a, 1 / q];
};
/** The good parameters if x ranges over [−B, B], or over all numbers if B is infinite: intervals, each end with a mark whether it belongs. */
export type End = [number, boolean];
export const shadow = (c: Condition, B: number): [End, End][] => {
  const [far, all] = [Infinity, B === Infinity];
  if (c === "inverse") return all ? [[[-far, false], [0, false]], [[0, false], [far, false]]] : [[[-far, false], [-1 / B, true]], [[1 / B, true], [far, false]]];
  if (c === "square") return [[[0, true], all ? [far, false] : [B * B, true]]];
  if (c === "inverse square") return [[all ? [0, false] : [1 / (B * B), true], [far, false]]];
  return [[[-far, false], [B >= 2 ? 1 / 4 : (B - 1) / (B * B), true]]];
};
