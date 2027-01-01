/** before[a][b]: a comes before b. Always closed: if a comes before b and b before c, then a before c. */
export type Order = boolean[][];

export const order = (n: number, first: [number, number][]): Order =>
  first.reduce<Order>((o, [a, b]) => decide(o, a, b), Array.from({ length: n }, () => Array(n).fill(false)));

/** Put a before b, and with it everything up to a before everything from b on. */
export const decide = (o: Order, a: number, b: number): Order => o.map((r, x) => r.map((v, y) => v || ((x === a || o[x][a]) && (y === b || o[b][y]))));

/** The pairs about which nothing is said yet. */
export const open = (o: Order): [number, number][] => o.flatMap((r, a) => r.flatMap((_, b): [number, number][] => (a < b && !o[a][b] && !o[b][a] ? [[a, b]] : [])));

/** How many stand before each thing in the longest row that ends with it. */
export const levels = (o: Order): number[] => {
  const level = (b: number): number => Math.max(0, ...o.flatMap((r, a) => (r[b] ? [level(a) + 1] : [])));
  return o.map((_, b) => level(b));
};

/** The pairs between which nothing stands: these arrows are drawn. */
export const direct = (o: Order): [number, number][] => o.flatMap((r, a) => r.flatMap((v, b): [number, number][] => (v && !o.some((_, c) => o[a][c] && o[c][b]) ? [[a, b]] : [])));
