/** The hours of a round of n, some of them painted. `way`: one sees which hour is next. Otherwise only which are neighbours. */
export function symmetries(n: number, painted: boolean[], way: boolean) {
  const all: ((x: number) => number)[] = [];
  for (const s of way ? [1] : [1, -1]) for (let k = 0; k < n; k++) all.push((x) => (((s * x + k) % n) + n) % n);
  return all.filter((h) => painted.every((p, x) => painted[h(x)] === p));
}
/** For each hour the least one that looks like it. */
export const alike = (n: number, hs: ((x: number) => number)[]) => Array.from({ length: n }, (_, x) => Math.min(...hs.map((h) => h(x))));
