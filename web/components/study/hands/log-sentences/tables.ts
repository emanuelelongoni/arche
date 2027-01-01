/** A claim about cards: may[p][q], with p = 1 for a vowel and q = 1 for an even number. */
export type May = [[boolean, boolean], [boolean, boolean]];
/** What a card that shows one side may have on the other. */
export const back = (may: May, side: "p" | "q", v: 0 | 1): [boolean, boolean] => (side === "p" ? [may[v][0], may[v][1]] : [may[0][v], may[1][v]]);

/** A table for three letters: t[4p + 2q + r]. */
export type Table = boolean[];
export type Ask = { leaf: boolean; at: number[] } | { ask: number; yes: Ask; no: Ask };
const LINES = [0, 1, 2, 3, 4, 5, 6, 7];
/** Asks for one letter after the other in the given order, and stops where nothing is left to ask. */
export function ask(t: Table, order: number[], at = LINES): Ask {
  if (at.every((l) => t[l] === t[at[0]])) return { leaf: t[at[0]], at };
  const bit = 4 >> order[0];
  return { ask: order[0], yes: ask(t, order.slice(1), at.filter((l) => l & bit)), no: ask(t, order.slice(1), at.filter((l) => !(l & bit))) };
}
export const ends = (a: Ask): { leaf: boolean; path: [number, boolean][] }[] =>
  "leaf" in a ? [{ leaf: a.leaf, path: [] }] : [...ends(a.yes).map((e) => ({ ...e, path: [[a.ask, true] as [number, boolean], ...e.path] })), ...ends(a.no).map((e) => ({ ...e, path: [[a.ask, false] as [number, boolean], ...e.path] }))];
