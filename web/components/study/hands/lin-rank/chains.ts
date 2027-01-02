// Which lists of numbers are the ranks of I, A, A², …? What is lost in one step may not grow.

/** How many dimensions are lost from each member of the list to the next. */
export const drops = (ranks: number[]) => ranks.slice(1).map((r, k) => ranks[k] - r);
/** The first place at which more is lost than in the step before, or −1. */
export const grows = (ranks: number[]) => drops(ranks).findIndex((d, k, all) => k > 0 && d > all[k - 1]);
/** A map with these ranks, if the drops never grow: chains of basis vectors that end in 0, by their lengths, and how many vectors stay where they are. */
export function chains(ranks: number[]) {
  const d = drops(ranks);
  return { lengths: Array.from({ length: d[0] }, (_, j) => d.filter((x) => x > j).length), kept: ranks[ranks.length - 1] };
}
/** The list after one of its members was pulled: the others give way, so that no rank is larger than the one before. */
export const pulled = (ranks: number[], at: number, to: number) => ranks.map((r, k) => (k === at ? to : k < at ? Math.max(r, to) : Math.min(r, to)));
/** The matrix of the map that `chains` describes. */
export function matrix(ranks: number[]) {
  const { lengths } = chains(ranks);
  const a = Array.from({ length: ranks[0] }, () => Array<number>(ranks[0]).fill(0));
  let at = 0;
  for (const l of lengths) {
    for (let i = 1; i < l; i++) a[at + i][at + i - 1] = 1;
    at += l;
  }
  for (; at < ranks[0]; at++) a[at][at] = 1;
  return a;
}
