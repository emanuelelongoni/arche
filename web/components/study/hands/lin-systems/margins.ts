/** The table with four numbers of one's own in its first two rows and columns, and all others from the sums. The last one is forced twice. */
export function fill([a, b, c, d]: number[], r: number[], k: number[]) {
  const x = [r[0] - a - b, r[1] - c - d];
  const y = [k[0] - a - c, k[1] - b - d];
  const byRow = r[2] - y[0] - y[1];
  const byColumn = k[2] - x[0] - x[1];
  return { table: [[a, b, x[0]], [c, d, x[1]], [y[0], y[1], byRow]], byRow, byColumn };
}
