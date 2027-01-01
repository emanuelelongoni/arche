/** Questions about k tosses: a set of coins is a number whose binary digits say which coins are in it. Yes if the number of heads in the set is odd. */
export const yes = (set: number, toss: number) => {
  let odd = 0;
  for (let b = set & toss; b; b &= b - 1) odd ^= 1;
  return odd === 1;
};
/** How many different rows of answers come, and the first row that never comes, if there is one. */
export function rows(sets: number[], k: number) {
  const seen = new Set<number>();
  for (let t = 0; t < 2 ** k; t++) seen.add(sets.reduce((a, s, i) => a + (yes(s, t) ? 2 ** i : 0), 0));
  let missing: boolean[] | null = null;
  for (let r = 2 ** sets.length - 1; r >= 0 && !missing; r--) if (!seen.has(r)) missing = sets.map((_, i) => Boolean(r & (2 ** i)));
  return { seen: seen.size, all: 2 ** sets.length, missing };
}
