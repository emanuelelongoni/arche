// Power series on the border of their circle, the rhythm of a lamp, and the weights (1 - x)x^k.

export type Z = [number, number];
export const POWERS = [0, 1, 2];
/** The partial sums of z^n / n^p for n = 1, ..., N, from 0 on. */
export function partial([a, b]: Z, p: number, N: number): Z[] {
  const out: Z[] = [[0, 0]];
  let [x, y] = [1, 0];
  for (let n = 1; n <= N; n++) {
    [x, y] = [x * a - y * b, x * b + y * a];
    out.push([out[n - 1][0] + x / n ** p, out[n - 1][1] + y / n ** p]);
  }
  return out;
}
/** With the size r/100 and the angle in degrees. */
export const point = (r: number, angle: number): Z => [Math.cos((angle * Math.PI) / 180) * (r / 100), Math.sin((angle * Math.PI) / 180) * (r / 100)];
export type Fate = "all" | "signs" | "none" | "away" | "round";
/** What the series does at the point: absolute value, value by turning only, terms without bound, runs away, or goes round for ever. */
export function fate(r: number, angle: number, p: number): Fate {
  if (r < 100) return "all";
  if (r > 100) return "none";
  if (p === 2) return "all";
  if (angle % 360 === 0) return "away";
  return p === 1 ? "signs" : "round";
}
/** The share of steps at which the lamp is on. */
export const share = (on: boolean[]) => on.filter(Boolean).length / on.length;
/** The average of the repeated rhythm with the weights (1 - x)x^k. */
export const faded = (on: boolean[], x: number) => (on.reduce((s, v, k) => s + (v ? x ** k : 0), 0) * (1 - x)) / (1 - x ** on.length);
/** The average of the first n steps. */
export const plain = (on: boolean[], n: number) => Array.from({ length: n }, (_, k) => (on[k % on.length] ? 1 : 0) as number).reduce((a, b) => a + b, 0) / n;
