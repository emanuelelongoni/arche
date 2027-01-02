import { mul, type Perm } from "./perm.ts";

/** The three days: which team plays team 1 (here 0) decides the day. Day d has the matches {0, d + 1} and the other two. */
export const dayOf = (a: number, b: number) => (a === 0 ? b : b === 0 ? a : 6 - a - b) - 1;
/** What a shuffle of four teams does with the days. */
export const note = (p: Perm): Perm => [0, 1, 2].map((d) => dayOf(p[0], p[d + 1]));
const orders = (l: number[]): number[][] => (l.length ? l.flatMap((a) => orders(l.filter((b) => b !== a)).map((r) => [a, ...r])) : [[]]);
export const ALL: Perm[] = orders([0, 1, 2, 3]);
const V: Perm[] = [[0, 1, 2, 3], [1, 0, 3, 2], [2, 3, 0, 1], [3, 2, 1, 0]];
/** Six columns, one for each note. The first in each column leaves the last team where it is. */
export const COLUMNS: Perm[][] = ALL.filter((p) => p[3] === 3).map((s) => V.map((v) => mul(v, s)));
