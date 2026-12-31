export const N = 400;
/** The closed set: two stretches, a single point, and the right end. */
export const PIECES = [
  [20, 100],
  [150, 150],
  [210, 300],
  [400, 400],
];
export const inside = (i: number) => PIECES.some(([a, b]) => a <= i && i <= b);
export const GIVEN: { name: string; at: (x: number) => number }[] = [
  { name: "a wave", at: (x) => Math.cos(9 * x) },
  { name: "a ramp", at: (x) => 2 * x - 1 },
  { name: "a jagged line", at: (x) => 2 * Math.abs(((x * 7) % 2) - 1) - 1 },
];
/** At each grid point the distance to the nearest marked one, in steps. */
const away = (mark: boolean[]): number[] => {
  const d = mark.map((m) => (m ? 0 : Infinity));
  for (let i = 1; i <= N; i++) d[i] = Math.min(d[i], d[i - 1] + 1);
  for (let i = N - 1; i >= 0; i--) d[i] = Math.min(d[i], d[i + 1] + 1);
  return d;
};
/** One round, at the grid points only: a function between −c/3 and c/3 that has these values at the grid points of the set where h is in the lower and in the upper third. Between grid points the drawing joins the values, and there the bound for the error need not hold. */
export const guess = (h: number[], c: number): number[] => {
  const index = Array.from({ length: N + 1 }, (_, i) => i);
  const low = away(index.map((i) => inside(i) && h[i] <= -c / 3));
  const high = away(index.map((i) => inside(i) && h[i] >= c / 3));
  return index.map((i) => (low[i] === Infinity && high[i] === Infinity ? 0 : low[i] === Infinity ? c / 3 : high[i] === Infinity ? -c / 3 : ((c / 3) * (low[i] - high[i])) / (low[i] + high[i])));
};
/** The sum of the first n corrections, on the grid. */
export const after = (which: number, n: number): number[] => {
  const f = Array.from({ length: N + 1 }, (_, i) => GIVEN[which].at(i / N));
  let [sum, c] = [f.map(() => 0), 1];
  for (let k = 0; k < n; k++) {
    const g = guess(f.map((v, i) => v - sum[i]), c);
    sum = sum.map((v, i) => v + g[i]);
    c = (2 * c) / 3;
  }
  return sum;
};
