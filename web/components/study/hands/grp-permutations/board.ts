// The sliding puzzle: sixteen cells in rows of four, and in each the number of its tile, 0 for the empty one.

export const HOME = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 0];
export const ASKED = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 14, 0];
/** Three tiles moved round. This can be put right. */
export const ROUND = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 15, 11, 13, 14, 12, 0];
/** Whether the cell is one from which the tile can move into the empty cell. */
export const free = (b: number[], i: number) => {
  const e = b.indexOf(0);
  return Math.abs((i >> 2) - (e >> 2)) + Math.abs((i % 4) - (e % 4)) === 1;
};
export const moved = (b: number[], i: number) => {
  const e = b.indexOf(0);
  return b.map((t, j) => (j === e ? b[i] : j === i ? 0 : t));
};
/** How many exchanges bring the sixteen things home, at least. */
export const away = (b: number[]) => {
  const p = b.map((t) => (t + 15) % 16);
  const seen = new Set<number>();
  let c = 0;
  p.forEach((_, i) => {
    if (seen.has(i)) return;
    c++;
    for (let x = i; !seen.has(x); x = p[x]) seen.add(x);
  });
  return 16 - c;
};
export const dark = (i: number) => ((i >> 2) + (i % 4)) % 2 === 0;
