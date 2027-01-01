/** Squares of the given widths, each with its middle at its place on the beam: how high each one begins. Where two would overlap, one stands on the other, the wider one below. */
export function stack(at: number[], width: number[]): number[] {
  const low = at.map(() => 0);
  const order = at.map((_, i) => i).sort((i, j) => width[j] - width[i]);
  order.forEach((i, k) => {
    const met = order.slice(0, k).filter((j) => Math.abs(at[i] - at[j]) < (width[i] + width[j]) / 2);
    low[i] = Math.max(0, ...met.map((j) => low[j] + width[j] + 1));
  });
  return low;
}

/** Average, variance and the average seen by the members, for groups that are all counted alike. The second average is null if there is no member. */
export function views(n: number[]) {
  const all = n.reduce((a, b) => a + b, 0);
  const squares = n.reduce((a, b) => a + b * b, 0);
  const mean = all / n.length;
  return { all, mean, variance: squares / n.length - mean * mean, inside: all ? squares / all : null };
}
