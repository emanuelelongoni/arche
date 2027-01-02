/** Grains on a table for X and Y with the values 1, 2, 3: t[y][x]. */
export type Table = number[][];
export const START: Table = [[2, 2, 2], [2, 2, 2], [2, 2, 2]];
export const RULES: { name: string; g: (x: number, y: number) => number }[] = [
  { name: "X + Y", g: (x, y) => x + y },
  { name: "X · Y", g: (x, y) => x * y },
  { name: "the larger one", g: (x, y) => Math.max(x, y) },
  { name: "(X − Y)²", g: (x, y) => (x - y) ** 2 },
];
/** The sum of g over all grains. */
export const total = (t: Table, g: (x: number, y: number) => number) => t.reduce((a, row, y) => a + row.reduce((b, n, x) => b + n * g(x + 1, y + 1), 0), 0);

/** May a grain go from each of these two cells to the two other corners of their rectangle? */
export const can = (t: Table, [x, y]: number[], [u, v]: number[]) => x !== u && y !== v && t[y][x] > 0 && t[v][u] > 0;
export function move(t: Table, [x, y]: number[], [u, v]: number[]): Table {
  const out = t.map((r) => [...r]);
  out[y][x]--;
  out[v][u]--;
  out[y][u]++;
  out[v][x]++;
  return out;
}
