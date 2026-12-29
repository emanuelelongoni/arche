/** A part of the interval [0, 8], made of whole numbers and of the open stretches between them: cell 2k is the number k, cell 2k + 1 the numbers strictly between k and k + 1. */
export type Cells = boolean[];
export const LAST = 16;
export const TOP = 8;

/** The cells from i to j. */
export const from = (...runs: [number, number][]): Cells => Array.from({ length: LAST + 1 }, (_, c) => runs.some(([i, j]) => i <= c && c <= j));

/** The runs of neighbouring cells. They are the largest connected parts. */
export const pieces = (s: Cells) => {
  const out: [number, number][] = [];
  s.forEach((on, c) => {
    if (!on) return;
    if (c && s[c - 1]) out[out.length - 1][1] = c;
    else out.push([c, c]);
  });
  return out;
};

/** The image under x ↦ |x − 4|, in the same cells, of which only those up to 4 are used. */
export const folded = (s: Cells): Cells => s.map((_, c) => c <= TOP && (!!s[TOP + c] || !!s[TOP - c]));

/** The cell to which a cell goes. */
export const fold = (c: number) => Math.abs(c - TOP);

/** A number of the cell, for words: 3, or 3.5 for the stretch from 3 to 4. */
export const name = (c: number) => (c % 2 ? `${(c - 1) / 2}.5` : `${c / 2}`);

/** The first cell that is missing between two cells of the set, or −1. */
export const missing = (s: Cells) => {
  const p = pieces(s);
  return p.length > 1 ? p[0][1] + 1 : -1;
};
