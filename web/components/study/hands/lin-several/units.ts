/** Matrices with a single 1. A place is a pair of the numbers of its row and its column, from 0. */
export type Place = [number, number];
/** Two different places whose matrices do not commute. */
export const quarrel = ([i, j]: Place, [k, l]: Place) => !(i === k && j === l) && (j === k || l === i);
/** All pairs of chosen places whose matrices do not commute. */
export const quarrels = (p: Place[]) => p.flatMap((a, x) => p.slice(x + 1).filter((b) => quarrel(a, b)).map((b) => [a, b] as [Place, Place]));
/** The dimension of the space spanned by the identity and the matrices of these places. */
export const dimension = (p: Place[], n: number) => p.length + (p.filter(([i, j]) => i === j).length === n ? 0 : 1);
export const most = (n: number) => Math.floor((n * n) / 4) + 1;
/** The block with the first k rows and the last n − k columns. */
export const block = (n: number, k: number): Place[] => Array.from({ length: k * (n - k) }, (_, t) => [Math.floor(t / (n - k)), k + (t % (n - k))]);
