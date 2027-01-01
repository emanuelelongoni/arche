/** A tree of leaves and forks. */
export type Tree = null | [Tree, Tree];
export const RULES = [
  { name: "add them", of: (v: number, w: number) => v + w },
  { name: "add them, and 1", of: (v: number, w: number) => v + w + 1 },
  { name: "the larger, and 1", of: (v: number, w: number) => Math.max(v, w) + 1 },
];
/** The function that gives a at a leaf, and at a fork what the rule makes of the two values found. */
export const run = (t: Tree, a: number, r: number): number => (t ? RULES[r].of(run(t[0], a, r), run(t[1], a, r)) : a);
export const leaves = (t: Tree) => run(t, 1, 0);
export const forks = (t: Tree) => run(t, 0, 1);
/** A leaf at the place becomes a fork, a fork becomes a leaf. A place is a word of 0 (left) and 1 (right). */
export const turn = (t: Tree, at: string): Tree => (at === "" ? (t ? null : [null, null]) : t ? [at[0] === "0" ? turn(t[0], at.slice(1)) : t[0], at[0] === "1" ? turn(t[1], at.slice(1)) : t[1]] : t);

/** Books: each is the list of the numbers of the books that are bound into it, all printed before. */
export type Shelf = number[][];
export const same = (a: number[], b: number[]) => a.length === b.length && a.every((x) => b.includes(x));
export const height = (s: Shelf, i: number): number => (s[i].length ? 1 + Math.max(...s[i].map((j) => height(s, j))) : 0);
