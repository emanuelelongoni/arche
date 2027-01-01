// Tables with n symbols and an identity, the symbol 0, in which each symbol stands once in every row and column.

import { upTo } from "./groups.ts";
import { bracketsMatter, type Table } from "./tables.ts";

/** A table that is not yet full: −1 stands for an empty place. */
export const begun = (n: number): Table => upTo(n).map((i) => upTo(n).map((j) => (i && j ? -1 : i + j)));

/** The symbols that may stand at a place: those that stand nowhere else in its row or its column. */
export const allowed = (t: Table, i: number, j: number) => upTo(t.length).filter((v) => t.every((r, k) => (k === j || t[i][k] !== v) && (k === i || r[j] !== v)));

/** All ways to fill in the empty places. */
export function completions(t: Table): Table[] {
  const at = upTo(t.length ** 2).map((k) => [Math.floor(k / t.length), k % t.length]);
  const out: Table[] = [];
  const now = t.map((r) => [...r]);
  (function next(k: number) {
    while (k < at.length && now[at[k][0]][at[k][1]] >= 0) k++;
    if (k === at.length) return void out.push(now.map((r) => [...r]));
    const [i, j] = at[k];
    for (const v of allowed(now, i, j)) {
      now[i][j] = v;
      next(k + 1);
    }
    now[i][j] = -1;
  })(0);
  return out;
}

const known = new Map<number, { t: Table; group: boolean }[]>();
/** All full tables with n symbols. Such a table belongs to a group exactly if the brackets do not matter. */
export function squares(n: number) {
  if (!known.has(n)) known.set(n, completions(begun(n)).map((t) => ({ t, group: !bracketsMatter(t) })));
  return known.get(n)!;
}
/** The full tables that agree with what is filled in, how many of them belong to groups, and what stands in all of them. */
export function left(t: Table) {
  const all = squares(t.length).filter((s) => t.every((r, i) => r.every((v, j) => v < 0 || v === s.t[i][j])));
  const common = t.map((r, i) => r.map((v, j) => (v >= 0 || !all.length || all.some((s) => s.t[i][j] !== all[0].t[i][j]) ? -1 : all[0].t[i][j])));
  return { all: all.map((s) => s.t), groups: all.filter((s) => s.group).length, common };
}
