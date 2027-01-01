/** Families X_i with fewer elements than their partners Y_i. `F` gives to each element, family by family, one value in every column. */
export const PARTNERS = [3, 2, 4];
export const FAMILIES = [0, 0, 1, 2, 2, 2];
export const START = [
  [0, 1, 2],
  [2, 0, 3],
  [1, 0, 1],
  [2, 1, 0],
  [0, 1, 3],
  [1, 1, 1],
];
/** What a family reaches in its own column. */
export const reached = (F: number[][], i: number) => new Set(F.filter((_, k) => FAMILIES[k] === i).map((r) => r[i]));
/** In each column the first value that its own family does not reach. */
export const missed = (F: number[][]) => PARTNERS.map((n, i) => Array.from({ length: n }, (_, v) => v).find((v) => !reached(F, i).has(v))!);
