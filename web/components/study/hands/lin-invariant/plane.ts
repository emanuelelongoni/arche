import { mod } from "../lin-shared/exact.ts";

export type M2 = number[][];
export type V2 = [number, number];
export const act = (m: M2, [x, y]: V2): V2 => [m[0][0] * x + m[0][1] * y, m[1][0] * x + m[1][1] * y];
export const product = (a: M2, b: M2): M2 => a.map((r) => [0, 1].map((j) => r[0] * b[0][j] + r[1] * b[1][j]));
export const trace = (m: M2) => m[0][0] + m[1][1];
export const det = (m: M2) => m[0][0] * m[1][1] - m[0][1] * m[1][0];
export const scalar = (m: M2) => !m[0][1] && !m[1][0] && m[0][0] === m[1][1];
/** A direction that the map keeps with the factor l, if l is an eigenvalue and the map is not a multiple of 1. */
export const direction = (m: M2, l: number): V2 => {
  const [r, s] = [[m[0][0] - l, m[0][1]], [m[1][0], m[1][1] - l]];
  const [a, b] = Math.hypot(...r) > Math.hypot(...s) ? r : s;
  return [b, -a];
};
/** Whether a whole point of this direction lies on the sheet, so that the reader can pull a vector there. */
export const nearby = (m: M2, l: number, most = 4) => {
  const [x, y] = direction(m, l).map(Math.abs);
  const gcd = (a: number, b: number): number => (b ? gcd(b, a % b) : a);
  return Number.isInteger(l) && Math.max(x, y) / gcd(x, y) <= most;
};
/** The parts of v along (1, 1) and (1, −2), in thirds. */
export const parts = ([x, y]: V2) => [2 * x + y, x - y];
/** Tⁿv for the map of the reading, with the factors 5 and 2. */
export const after = (v: V2, n: number): V2 => {
  const [a, b] = parts(v);
  return [(a * 5 ** n + b * 2 ** n) / 3, (a * 5 ** n - 2 * b * 2 ** n) / 3];
};
/** The lines through 0 over the remainders by p that the map keeps, each by its first point, with the factor. */
export const keptLines = (m: M2, p: number) =>
  [...Array.from({ length: p }, (_, k): V2 => [1, k]), [0, 1] as V2].flatMap((v) => {
    const w = act(m, v).map((n) => mod(n, p));
    const l = v[0] ? w[0] : w[1];
    return w[0] === mod(l * v[0], p) && w[1] === mod(l * v[1], p) ? [{ v, l }] : [];
  });
/** The table as a symmetric part and one that changes its sign, given by the entry above the diagonal of each. Not possible if 2 = 0 and b, c are different. */
export const mirrored = (b: number, c: number, p: number): [[number, number], [number, number]] | null =>
  p === 2 ? (mod(b - c, 2) ? null : [[mod(b, 2), 1], [0, 1]]) : p ? [[mod((b + c) * ((p + 1) / 2), p), 1], [mod((b - c) * ((p + 1) / 2), p), 1]] : [[b + c, 2], [b - c, 2]];
