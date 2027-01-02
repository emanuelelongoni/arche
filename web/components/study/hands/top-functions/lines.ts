/** The contour lines after n rounds, from 0 to 1. In each round every gap gets a new line, which divides it as q to 1 − q. */
export const lines = (n: number, q: number): number[] => {
  let p = [0, 1];
  for (let i = 0; i < n; i++) p = p.flatMap((a, k) => (k + 1 < p.length ? [a, a + q * (p[k + 1] - a)] : [a]));
  return p;
};
/** The height of x after n rounds: the least number of a line that has x on the side of the sea, or 1. */
export const height = (n: number, q: number, x: number): number => {
  const k = lines(n, q).findIndex((p) => x < p);
  return k < 0 ? 1 : k / 2 ** n;
};
