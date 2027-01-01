// Six finite sets with all maps between them, and what is left if some of them are kept.
export const SETS = [
  { name: "∅", n: 0 },
  { name: "{1}", n: 1 },
  { name: "{pear}", n: 1 },
  { name: "{1, 2}", n: 2 },
  { name: "{pear, plum}", n: 2 },
  { name: "{a, b}", n: 2 },
];
const factorial = (n: number): number => (n > 1 ? n * factorial(n - 1) : 1);
/** For each set the number of ways to choose a kept one and an isomorphism to it. */
export const waysBack = (kept: number[]) => SETS.map(({ n }) => kept.filter((k) => SETS[k].n === n).length * factorial(n));
/** Two kept sets that are isomorphic, or null. */
export const twins = (kept: number[]) => kept.flatMap((a) => kept.filter((b) => a < b && SETS[a].n === SETS[b].n).map((b) => [a, b]))[0] ?? null;
