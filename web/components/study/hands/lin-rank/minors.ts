/** The determinant of a small square table, by its first row. The empty table has the determinant 1. */
export const det = (a: number[][]): number => (a.length ? a[0].reduce((s, x, j) => s + (j % 2 ? -1 : 1) * x * det(a.slice(1).map((r) => r.filter((_, k) => k !== j))), 0) || 0 : 1);
export const part = (a: number[][], rows: number[], cols: number[]) => rows.map((i) => cols.map((j) => a[i][j]));
/** All choices of k numbers from 0, …, n − 1. */
export const choices = (n: number, k: number): number[][] => (k ? (n ? [...choices(n - 1, k), ...choices(n - 1, k - 1).map((c) => [...c, n - 1])] : []) : [[]]);
/** The square parts of size k with a determinant other than 0. */
export const good = (a: number[][], k: number) => choices(a.length, k).flatMap((rows) => choices(a[0].length, k).filter((cols) => det(part(a, rows, cols))).map((cols) => ({ rows, cols })));
/** The rank, as the size of the largest such part. */
export const size = (a: number[][]) => [3, 2, 1, 0].find((k) => k <= Math.min(a.length, a[0].length) && good(a, k).length)!;
