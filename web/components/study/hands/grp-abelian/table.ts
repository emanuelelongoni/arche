/* Coins passed among four friends. */
export const NAMES = ["Anna", "Berta", "Carla", "Dora"];
export type Lines = [number, number][];
export const TABLES: { name: string; lines: Lines }[] = [
  { name: "all know each other", lines: [[0, 1], [0, 2], [0, 3], [1, 2], [1, 3], [2, 3]] },
  { name: "Anna and Berta do not", lines: [[0, 2], [0, 3], [1, 2], [1, 3], [2, 3]] },
  { name: "a ring", lines: [[0, 1], [1, 2], [2, 3], [0, 3]] },
];
export const friends = (lines: Lines, i: number) => lines.filter((l) => l.includes(i)).map(([a, b]) => (a === i ? b : a));

/** The friend i gives one coin to each acquaintance, or takes one from each if `way` is −1. */
export function move(at: number[], lines: Lines, i: number, way: 1 | -1) {
  const of = friends(lines, i);
  return at.map((c, j) => (j === i ? c - way * of.length : of.includes(j) ? c + way : c));
}
/** Who has everything while all the others have nothing, or −1. */
export const owner = (at: number[]) => (at.filter(Boolean).length === 1 ? at.findIndex((c) => c > 0) : -1);
