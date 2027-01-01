// An operation on a small set, given by its table: t[x][y] is the product xy.

export type Table = number[][];
const all = (t: Table) => t.map((_, i) => i);
/** Three elements for which the brackets matter. */
export function bracketsMatter(t: Table): [number, number, number] | null {
  for (const x of all(t)) for (const y of all(t)) for (const z of all(t)) if (t[t[x][y]][z] !== t[x][t[y][z]]) return [x, y, z];
  return null;
}
/** The four halves of the laws for a chosen e: for each the first element for which it fails, or -1 if it holds. */
export const halves = (t: Table, e: number) => ({
  left: all(t).findIndex((x) => t[e][x] !== x),
  right: all(t).findIndex((x) => t[x][e] !== x),
  before: all(t).findIndex((a) => !all(t).some((b) => t[b][a] === e)),
  behind: all(t).findIndex((a) => !all(t).some((b) => t[a][b] === e)),
});
export const isGroup = (t: Table) => !bracketsMatter(t) && all(t).some((e) => Object.values(halves(t, e)).every((x) => x < 0));
/** a, x, y with x ≠ y and ax = ay (on the left), or xa = ya (on the right). */
export function cannotCancel(t: Table, side: "left" | "right"): [number, number, number] | null {
  for (const a of all(t)) for (const x of all(t)) for (const y of all(t)) if (x < y && (side === "left" ? t[a][x] === t[a][y] : t[x][a] === t[y][a])) return [a, x, y];
  return null;
}
