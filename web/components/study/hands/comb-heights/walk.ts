// A yard of COLS × ROWS stones. A corner is [column, row], counted from the lower left; one stone is missing.
export const COLS = 5;
export const ROWS = 3;
export const HOLE = [1, 1];
export type Corner = number[];

/** 1 if the step crosses the line from the middle of the hole to the right upwards, −1 downwards, 0 otherwise. */
export const crosses = ([a, b]: Corner, [c, d]: Corner) => (a === c && a > HOLE[0] && Math.min(b, d) === HOLE[1] && b !== d ? Math.sign(d - b) : 0);
export const steps = (way: Corner[]) => way.slice(1).map((y, i) => crosses(way[i], y));
export const inside = ([a, b]: Corner) => a >= 0 && a <= COLS && b >= 0 && b <= ROWS;
/** The way on to a corner, first along the row and then along the column. */
export function towards(way: Corner[], [c, d]: Corner): Corner[] {
  const out = [...way];
  for (let [a, b] = out.at(-1)!; a !== c || b !== d; ) {
    if (a !== c) a += Math.sign(c - a);
    else b += Math.sign(d - b);
    out.push([a, b]);
  }
  return out;
}
