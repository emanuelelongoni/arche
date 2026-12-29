/** What the evenings after a day n, with no more rain, add up to: the sum of 1/k² for all k > n. */
export const rest = (n: number) => {
  let s = (Math.PI * Math.PI) / 6;
  for (let k = 1; k <= n; k++) s -= 1 / (k * k);
  return s;
};

/** The averages in the evenings of the first `evenings` days, for rain on the days in the list and none after them. */
export function averages(rain: number[], evenings = rain.length) {
  let sum = 0;
  return Array.from({ length: evenings }, (_, i) => (sum += rain[i] ?? 0) / (i + 1));
}

/** The sum of the squares of the rain, and that of the averages of all evenings, without end. */
export function squares(rain: number[]) {
  const total = rain.reduce((s, x) => s + x, 0);
  return { rain: rain.reduce((s, x) => s + x * x, 0), averages: averages(rain).reduce((s, x) => s + x * x, 0) + total * total * rest(rain.length) };
}
