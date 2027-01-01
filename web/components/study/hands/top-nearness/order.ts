// Finite spaces as preorders: `le[x][y]` says that every open set that contains x contains y.

export type Order = boolean[][];
const upTo = (n: number) => Array.from({ length: n }, (_, i) => i);
export const discrete = (n: number): Order => upTo(n).map((x) => upTo(n).map((y) => x === y));

/** The smallest preorder with these arrows: add x ≤ z for x ≤ y ≤ z until nothing is new. */
export function closed(le: Order): Order {
  const r = le.map((row, x) => row.map((v, y) => v || x === y));
  for (const y of upTo(r.length)) for (const x of upTo(r.length)) for (const z of upTo(r.length)) r[x][z] ||= r[x][y] && r[y][z];
  return r;
}
/** Put an arrow, or take it away. Taking one away fails, and changes nothing, if a way round goes through a third point `by`. */
export function toggle(le: Order, x: number, y: number): { le: Order; added: [number, number][]; by?: number } {
  if (le[x][y]) {
    const by = upTo(le.length).find((z) => z !== x && z !== y && le[x][z] && le[z][y]);
    return by === undefined ? { le: le.map((row, i) => row.map((v, j) => v && !(i === x && j === y))), added: [] } : { le, added: [], by };
  }
  const next = closed(le.map((row, i) => row.map((v, j) => v || (i === x && j === y))));
  return { le: next, added: upTo(le.length).flatMap((i) => upTo(le.length).flatMap((j): [number, number][] => (next[i][j] && !le[i][j] && !(i === x && j === y) ? [[i, j]] : []))) };
}
/** The sets that go up, the small ones first. */
export function opens(le: Order): number[][] {
  const n = le.length;
  return upTo(2 ** n)
    .map((m) => upTo(n).filter((x) => m & (1 << x)))
    .filter((u) => u.every((x) => upTo(n).every((y) => !le[x][y] || u.includes(y))))
    .sort((a, b) => a.length - b.length || a.join().localeCompare(b.join()));
}
const orders = (n: number): number[][] => (n ? orders(n - 1).flatMap((p) => upTo(n).map((i) => [...p.slice(0, i), n - 1, ...p.slice(i)])) : [[]]);
/** How many different preorders one gets by writing the names at the points in all ways. */
export const namings = (le: Order) => new Set(orders(le.length).map((p) => p.map((x) => p.map((y) => +le[x][y]).join("")).join())).size;
/** The points that no open set tells apart. */
export const classes = (le: Order) =>
  upTo(le.length)
    .map((x) => upTo(le.length).filter((y) => le[x][y] && le[y][x]))
    .filter((c, x) => c[0] === x);
