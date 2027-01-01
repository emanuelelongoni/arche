// Things on a ring or in columns, and what a turn by one place does to them.

/** Every column of a table goes down by one place; what is chosen is told by row and column. */
export const down = (t: boolean[][]) => t.map((_, r) => t[(r - 1 + t.length) % t.length]);
/** After how many turns something is back for the first time. */
export function back<T>(x: T, turn: (x: T) => T): number {
  const key = JSON.stringify(x);
  let n = 1;
  for (let y = turn(x); JSON.stringify(y) !== key; y = turn(y)) n++;
  return n;
}
/** A tour, from the point 0 on. Turned by one place it passes through other points, and is again told from 0 on. */
export function onward(tour: number[]): number[] {
  const n = tour.length;
  const t = tour.map((x) => (x + 1) % n);
  const i = t.indexOf(0);
  return [...t.slice(i), ...t.slice(0, i)];
}
export const steps = (tour: number[]) => tour.map((x, i) => (tour[(i + 1) % tour.length] - x + tour.length) % tour.length);
