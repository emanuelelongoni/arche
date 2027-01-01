/** Average, variance and the average seen by the members, for groups that are all counted alike. The second average is null if there is no member. */
export function views(n: number[]) {
  const all = n.reduce((a, b) => a + b, 0);
  const squares = n.reduce((a, b) => a + b * b, 0);
  const mean = all / n.length;
  return { all, mean, variance: squares / n.length - mean * mean, inside: all ? squares / all : null };
}
