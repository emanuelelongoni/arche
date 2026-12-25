/** Cantor's number of a pair of whole numbers, counted from 0. */
export const codeOf = (m: number, n: number) => ((m + n) ** 2 + 3 * m + n) / 2;
/** The one pair with this number. */
export function pairOf(code: number): [number, number] {
  let d = Math.floor((Math.sqrt(8 * code + 1) - 1) / 2);
  // The root is rounded, so it may be one off for large numbers.
  while ((d * (d + 1)) / 2 > code) d--;
  while (((d + 1) * (d + 2)) / 2 <= code) d++;
  const m = code - (d * (d + 1)) / 2;
  return [m, d - m];
}
