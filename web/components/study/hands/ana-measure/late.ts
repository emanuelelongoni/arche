// Four sequences of functions with the limit 0, or without a limit, and the points that are not yet good at the time N:
// at some n >= N the error is still larger than 1/10. Lengths of these sets.

export const ACCURACY = 0.1;
export type Kind = "powers" | "tower" | "round" | "away";
/** The set as an interval, for the tower without its left end; for the powers without 1. */
export function late(kind: Kind, N: number): [number, number] {
  if (kind === "powers") return [ACCURACY ** (1 / N), 1];
  if (kind === "tower") return [0, 1 / N];
  return kind === "round" ? [0, 1] : [N, Infinity];
}
/** The block at step n of the walk, round after round: over [0, 1], then its two halves, its four quarters, … */
export function round(n: number): [number, number] {
  const k = Math.floor(Math.log2(n));
  const j = n - 2 ** k;
  return [j / 2 ** k, (j + 1) / 2 ** k];
}
/** The value of the n-th function at x. */
export function value(kind: Kind, n: number, x: number) {
  if (kind === "powers") return x === 1 ? 0 : x ** n;
  if (kind === "tower") return x > 0 && x < 1 / n ? n : 0;
  const [l, r] = kind === "round" ? round(n) : [n, n + 1];
  return x >= l && x <= r ? 1 : 0;
}
