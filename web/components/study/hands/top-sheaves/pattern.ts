/** Patterns of overlaps on the points 0 to 4: edges, and triangles that are filled. */
export const EDGES = [0, 1, 2, 3, 4].flatMap((i) => [0, 1, 2, 3, 4].filter((j) => j > i).map((j) => [i, j]));
export const TRIANGLES = EDGES.flatMap(([i, j]) => [0, 1, 2, 3, 4].filter((k) => k > j).map((k) => [i, j, k]));
const edge = (i: number, j: number) => EDGES.findIndex(([a, b]) => a === i && b === j);
export const sides = ([i, j, k]: number[]) => [edge(i, j), edge(j, k), edge(i, k)];

/** The edges, taken in order, that close no way around: a tree in each part of the pattern. */
export function tree(on: boolean[]) {
  const part = [0, 1, 2, 3, 4];
  return EDGES.map(([i, j], e) => {
    if (!on[e] || part[i] === part[j]) return false;
    const [from, to] = [part[j], part[i]];
    part.forEach((p, v) => p === from && (part[v] = to));
    return true;
  });
}

/** How many of the conditions d(i,j) + d(j,k) = d(i,k) do not follow from the others. */
export function rank(filled: number[][]) {
  const rows = filled.map((t) => {
    const [a, b, c] = sides(t);
    return EDGES.map((_, e): number => (e === a || e === b ? 1 : e === c ? -1 : 0));
  });
  let r = 0;
  for (let e = 0; e < EDGES.length; e++) {
    const p = rows.findIndex((row, i) => i >= r && Math.abs(row[e]) > 1e-9);
    if (p < 0) continue;
    [rows[r], rows[p]] = [rows[p], rows[r]];
    for (let i = r + 1; i < rows.length; i++) {
      const q = rows[i][e] / rows[r][e];
      if (q) rows[i] = rows[i].map((v, x) => v - q * rows[r][x]);
    }
    r++;
  }
  return r;
}

/** The numbers of the group: edges, those that heights can make 0, the independent conditions, and what is left. */
export function group(on: boolean[], filled: number[][]) {
  const edges = on.filter(Boolean).length;
  const zero = tree(on).filter(Boolean).length;
  const bound = rank(filled);
  return { edges, zero, bound, left: edges - zero - bound };
}
