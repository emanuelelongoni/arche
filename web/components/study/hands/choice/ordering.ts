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

/** Where the things stand in the picture, each level in its own column. */
export const places = (o: Order): [number, number][] => {
  const level = levels(o);
  return o.map((_, i) => {
    const row = level.flatMap((l, j) => (l === level[i] ? [j] : []));
    return [62 + 129 * level[i], 105 + 66 * (row.indexOf(i) - (row.length - 1) / 2)];
  });
};

/** The height at which an arrow passes the columns between its ends: clear of every thing there, with as little way up and down as possible. */
export const lane = (o: Order, a: number, b: number): number => {
  const [at, level] = [places(o), levels(o)];
  const between = at.flatMap(([, y], i) => (level[i] > level[a] && level[i] < level[b] ? [y] : []));
  const [y, v] = [at[a][1], at[b][1]];
  const way = (h: number) => Math.abs(h - y) + Math.abs(h - v);
  const free = [y, v, ...between.flatMap((h) => [h - 33, h + 33])].filter((h) => between.every((g) => Math.abs(h - g) >= 33));
  return free.reduce((h, g) => (way(g) < way(h) ? g : h));
};

/** The pairs between which nothing stands: these arrows are drawn. */
export const direct = (o: Order): [number, number][] => o.flatMap((r, a) => r.flatMap((v, b): [number, number][] => (v && !o.some((_, c) => o[a][c] && o[c][b]) ? [[a, b]] : [])));
