// A pile of books of length 24 (in twenty-fourths), pushed over the edge of a table, and sums cut into blocks.

export const LONG = 24;
/** Where the right ends lie, from the top book down, if book i sticks out by d[i] over what lies below it. */
export function ends(d: number[]): number[] {
  const out = [...d];
  for (let i = d.length - 2; i >= 0; i--) out[i] = out[i + 1] + d[i];
  return out;
}
/** The smallest number k such that the common centre of the upper k books is beyond the right edge of what carries them, or 0
 * if there is none. The numbers d must not be negative: a book that sticks out to the left is not noticed. */
export function tips(d: number[]): number {
  const right = ends(d);
  let sum = 0;
  for (let k = 1; k <= d.length; k++) {
    sum += right[k - 1] - LONG / 2;
    if (sum > k * (right[k] ?? 0)) return k;
  }
  return 0;
}
/** The terms 1/n^s from number 2^k to number 2^(k+1) - 1. */
export function block(s: number, k: number): number {
  let sum = 0;
  for (let n = 2 ** (k + 1) - 1; n >= 2 ** k; n--) sum += n ** -s;
  return sum;
}
