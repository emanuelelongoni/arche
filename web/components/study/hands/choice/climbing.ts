/** The subsets of {1, 2, 3} as numbers from 0 to 7, in the order in which they are shown. */
export const SUBSETS = [0, 1, 2, 4, 3, 5, 6, 7];

export const members = (s: number) => [1, 2, 3].filter((x) => (s >> (x - 1)) & 1);

export const inWords = (s: number) => (s ? `{${members(s).join(", ")}}` : "∅");

/** The sets that are looked at, one after the other, if each is the one before and its name. The name of the last one lies in it. */
export function climb(name: readonly number[]): number[] {
  const way = [0];
  for (;;) {
    const s = way[way.length - 1];
    const bit = 1 << (name[s] - 1);
    if (s & bit) return way;
    way.push(s | bit);
  }
}

/** The smaller of the two sets with the same name: the one before that name came in. */
export const first = (name: readonly number[], way: readonly number[]) => way.find((s) => name[s] === name[way[way.length - 1]])!;
