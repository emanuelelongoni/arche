/** Squared paper with m columns and n rows, closed up in both directions, or a window of the paper without end. */
export type Paper = { name: string; m: number; n: number; endless?: boolean };
export const PAPERS: Paper[] = [
  { name: "2 × 2", m: 2, n: 2 },
  { name: "4 × 3", m: 4, n: 3 },
  { name: "10 × 10", m: 10, n: 10 },
  { name: "Without end", m: 7, n: 7, endless: true },
];
export type Edge = { x: "a" | "b"; i: number; j: number };
/** The number of the column and row in which the point H lies. */
export const home = (p: Paper) => (p.endless ? 3 : 0);
export const edges = (p: Paper): Edge[] => (["a", "b"] as const).flatMap((x) => Array.from({ length: p.m * p.n }, (_, k) => ({ x, i: k % p.m, j: Math.floor(k / p.m) })));
/** Does the comb contain this arrow? Its back is the row through H, its teeth are the columns. */
export const comb = (p: Paper, { x, i, j }: Edge) => (x === "a" ? j === home(p) && (p.endless || i < p.m - 1) : p.endless || j < p.n - 1);
/** The letter c, n times. */
const pow = (c: string, n: number) => (n < 0 ? c.toUpperCase() : c).repeat(Math.abs(n));
/** The way in the comb from H to a point. */
export const way = (p: Paper, i: number, j: number) => pow("a", i - home(p)) + pow("b", j - home(p));
/** Where the arrow ends. On closed paper it may come back on the other side. */
export const end = (p: Paper, { x, i, j }: Edge): [number, number] => {
  const [u, v] = x === "a" ? [i + 1, j] : [i, j + 1];
  return p.endless ? [u, v] : [u % p.m, v % p.n];
};
/** The generator of an arrow: way there, letter, and the way back. */
export const generator = (p: Paper, e: Edge): [string, string, string] => {
  const [u, v] = end(p, e);
  const [i, j] = [u - home(p), v - home(p)];
  return [way(p, e.i, e.j), e.x, pow("b", -j) + pow("a", -i)];
};
export const sums = (w: string): [number, number] => {
  const n = (c: string) => [...w].filter((x) => x === c).length;
  return [n("a") - n("A"), n("b") - n("B")];
};
