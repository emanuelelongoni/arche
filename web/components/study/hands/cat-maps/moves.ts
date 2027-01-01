// Cups on saucers, and three tiles in a frame of four cells.

/** A way to match 0, 1, 2 with 0, 1, 2, as the list of its values. */
export type Match = number[];
export const undo = (f: Match): Match => f.map((_, y) => f.indexOf(y));
/** First f, then g. */
export const then = (g: Match, f: Match): Match => f.map((v) => g[v]);
/** i goes to y, and the one that was there takes the old place of i. */
export const send = (f: Match, i: number, y: number): Match => f.map((v, j) => (j === i ? y : v === y ? f[i] : v));
/** A rearrangement of three things in words. */
export function told(p: Match, names: string[]): string {
  const moved = p.flatMap((v, i) => (v === i ? [] : [i]));
  if (!moved.length) return "leave everything where it is";
  if (moved.length === 2) return `exchange ${names[moved[0]]} and ${names[moved[1]]}`;
  return moved.map((i) => `${names[i]} to the place of ${names[p[i]]}`).join(", ");
}

/** The four cells, read along the rows: what lies in each, 0 for nothing. */
export type Frame = [number, number, number, number];
export const NEXT = [[1, 2], [0, 3], [0, 3], [1, 2]];
/** Slides the tile in this cell into the empty one, if they are neighbours. */
export function slide(f: Frame, cell: number): Frame | null {
  const gap = f.indexOf(0);
  if (!NEXT[gap].includes(cell)) return null;
  return f.map((v, i) => (i === gap ? f[cell] : i === cell ? 0 : v)) as Frame;
}
/** All frames that can be reached from this one. */
export function reached(f: Frame): Frame[] {
  const all = [f];
  for (const g of all) for (const c of NEXT[g.indexOf(0)]) {
    const h = slide(g, c)!;
    if (!all.some((x) => x.join() === h.join())) all.push(h);
  }
  return all;
}
