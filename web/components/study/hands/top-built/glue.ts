// A function on [0, 1], straight between five knots, and three ways to glue points of the interval.

export const GLUINGS = ["the two ends", "t with 1 − t", "all from ¼ to ¾"];
export const height = (at: number[], t: number) => {
  const i = Math.min(Math.floor(t * 4), 3);
  return at[i] + (at[i + 1] - at[i]) * (t * 4 - i);
};
/** Two glued knots with different values, or null if the function takes the same value at glued points. */
export function clash(at: number[], how: number): [number, number] | null {
  const pairs: [number, number][] = how === 0 ? [[0, 4]] : how === 1 ? [[0, 4], [1, 3]] : [[1, 2], [2, 3], [1, 3]];
  return pairs.find(([i, j]) => at[i] !== at[j]) ?? null;
}
/** The function with the least change to the right that takes the same value at glued points. */
export const fitted = (at: number[], how: number) => (how === 0 ? [at[0], at[1], at[2], at[3], at[0]] : how === 1 ? [at[0], at[1], at[2], at[1], at[0]] : [at[0], at[1], at[1], at[1], at[4]]);
/** Are two numbers glued? */
export const glued = (s: number, t: number, how: number) => s === t || (how === 0 ? Math.abs(s - t) === 1 : how === 1 ? s + t === 1 : [s, t].every((v) => v >= 0.25 && v <= 0.75));
