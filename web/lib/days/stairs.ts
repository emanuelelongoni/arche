// A staircase of sixteen steps that seems to close. It is a real one: seen along the line x = y = z its last step seems to touch the first,
// which is three units further back and three units lower.

/** Steps along each side: right, towards the reader, left, and back. */
const SIDES = [6, 5, 3, 2];
export const STEPS = 16;
/** What one round leads further: as far to the right as to the front as up. That is the line of sight. */
export const ROUND = 3;
export const RISE = ROUND / STEPS;
export type Cell = { n: number; x: number; y: number; z: number };

const MOVES = [[1, 0], [0, 1], [-1, 0], [0, -1]];
const ONCE = SIDES.flatMap((k, side) => Array<number[]>(k).fill(MOVES[side]));
/** The step number n, on a staircase that goes on for ever. */
export function cell(n: number): Cell {
  const round = Math.floor(n / STEPS);
  let [x, y] = [round * ROUND, round * ROUND];
  for (let i = 0; i < n - round * STEPS; i++) (x += ONCE[i][0]), (y += ONCE[i][1]);
  return { n, x, y, z: n * RISE };
}
/** One round, begun at the step `from`: that is where the break is. */
export const flight = (from: number) => Array.from({ length: STEPS }, (_, i) => cell(from + i));
/** Where it may be broken without its last step hiding what should be seen: on the two sides that lead away from the reader. */
export const BREAKS = [16, 13, 15, 12, 14];

/** From where all is seen: the turn about the upright line, and how high one stands. */
export type View = { turn: number; lift: number };
export const TRUE_VIEW: View = { turn: Math.PI / 4, lift: Math.atan(Math.SQRT1_2) };
export function project(x: number, y: number, z: number, { turn, lift }: View): [number, number] {
  return [x * Math.sin(turn) - y * Math.cos(turn), (x * Math.cos(turn) + y * Math.sin(turn)) * Math.sin(lift) - z * Math.cos(lift)];
}
