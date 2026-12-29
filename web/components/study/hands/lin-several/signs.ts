/** The four vectors of signs, and what the matrix with the rows (a b c d), (b a d c), (c d a b), (d c b a) does. */
export const SIGNS = [
  [1, 1, 1, 1],
  [1, -1, 1, -1],
  [1, 1, -1, -1],
  [1, -1, -1, 1],
];
/** The letter at row i and column j. */
export const letter = (i: number, j: number) => i ^ j;
export const image = (n: number[], v: number[]) => v.map((_, i) => v.reduce((s, x, j) => s + n[letter(i, j)] * x, 0));
/** The factor k with Mv = kv for v ≠ 0, or null. */
export function factor(n: number[], v: number[]) {
  const w = image(n, v);
  const i = v.findIndex((x) => x !== 0);
  const k = w[i] / v[i];
  return w.every((x, j) => x === k * v[j]) ? k + 0 : null;
}
/** Four times the factors of the four vectors in w. */
export const parts = (w: number[]) => SIGNS.map((s) => s.reduce((t, x, i) => t + x * w[i], 0));
