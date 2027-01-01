// Jordan blocks by ranks, areas of whole vectors, and functions that come back after four derivatives.
import { QQ, q, rank, times } from "../lin-shared/exact.ts";

const upTo = (n: number) => Array.from({ length: n }, (_, i) => i);
/** For each number on the diagonal of a triangular matrix of whole numbers: the ranks of the powers of A − λ, and the sizes of the blocks. */
export function blocks(A: number[][]) {
  const n = A.length;
  return [...new Set(A.map((r, i) => r[i]))].map((value) => {
    const N = A.map((r, i) => r.map((x, j) => q(i === j ? x - value : x)));
    let P = A.map((r, i) => r.map((_, j) => q(i === j ? 1 : 0)));
    const ranks = [n];
    for (let k = 0; k < n; k++) ranks.push(rank(QQ, (P = times(QQ, P, N))));
    const falls = upTo(n).map((k) => ranks[k] - ranks[k + 1]);
    return { value, ranks, sizes: upTo(falls[0]).map((i) => falls.filter((x) => x > i).length) };
  });
}
/** The matrix made of blocks, with the entries 1 below the diagonal. */
export function jordan(of: { value: number; sizes: number[] }[]) {
  const all = of.flatMap(({ value, sizes }) => sizes.flatMap((s) => upTo(s).map((i) => ({ value, first: !i }))));
  return all.map((r, i) => all.map((_, j) => (i === j ? r.value : i === j + 1 && !r.first ? 1 : 0)));
}

const gcd = (a: number, b: number): number => (b ? gcd(b, a % b) : Math.abs(a));
/** The area det(v, Av) with its sign. */
export const area = ([[a, b], [c, d]]: number[][], x: number, y: number) => c * x * x + (d - a) * x * y - b * y * y || 0;
/** The least absolute value of the area for whole vectors that are not 0, and whether it is certain that no other vector gives less. */
export function least(A: number[][]) {
  const [[a, b], [c, d]] = A;
  const D = (a + d) ** 2 - 4 * (a * d - b * c);
  if (D >= 0 && Number.isInteger(Math.sqrt(D))) return { value: 0, sure: true };
  let value = Infinity;
  for (let x = 0; x <= 40; x++) for (let y = -40; y <= 40; y++) if (x || y) value = Math.min(value, Math.abs(area(A, x, y)));
  return { value, sure: D < 0 || value === gcd(gcd(c, d - a), b) };
}

/** a, b, c, d with y = a·eˣ + b·e⁻ˣ + c·cos x + d·sin x, from the values at 0 of y and its first three derivatives. */
export const parts = ([y0, y1, y2, y3]: number[]) => [(y0 + y1 + y2 + y3) / 4, (y0 - y1 + y2 - y3) / 4, (y0 - y2) / 2, (y1 - y3) / 2];
