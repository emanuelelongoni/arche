// Sets of socks from an endless row of pairs. Of the first pairs each is held in one of four ways, all further pairs in the same way.

/** Whether the upper and the lower sock of a pair are in the set. */
export type Pair = readonly [boolean, boolean];
export type Rest = "none" | "both" | "one";
export type Socks = { pairs: readonly Pair[]; rest: Rest };

/** The pairs in which a swap changes the set: those with exactly one sock in it. */
export const torn = (pairs: readonly Pair[]) => pairs.flatMap(([a, b], i) => (a === b ? [] : [i]));
export const swap = (pairs: readonly Pair[], i: number) => pairs.map((p, j): Pair => (j === i ? [p[1], p[0]] : p));
export const toggle = (pairs: readonly Pair[], i: number, side: 0 | 1) => pairs.map((p, j): Pair => (j === i ? (side ? [p[0], !p[1]] : [!p[0], p[1]]) : p));
/** The pairs that need a name, or null if no finite number of names is enough. */
export const names = ({ pairs, rest }: Socks) => (rest === "one" ? null : torn(pairs));
