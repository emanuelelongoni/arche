/** The pairs of rooms that change places: some of them near the middle, and perhaps all from `END` on. */
export const START = -2;
export const END = 4;
export type Pairs = { some: number[]; tail: boolean };
export const has = (a: Pairs, k: number) => (k >= END ? a.tail : a.some.includes(k));
/** What is left of a and of its copy, moved on by `step` pairs: the pairs that lie in exactly one of the two. */
export function left(a: Pairs, step: number): number[] {
  const out: number[] = [];
  for (let k = START; k < END + step; k++) if (has(a, k) !== has(a, k - step)) out.push(k);
  return out;
}
