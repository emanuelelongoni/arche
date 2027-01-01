// Four knights on nine cells. The cells are 1, …, 9, row by row; the cell 5 is never reached.
import { upTo } from "../grp-permutations/perm.ts";

export const ROUND = [1, 6, 7, 2, 9, 4, 3, 8];
/** Who stands on each cell, "w", "b" or nobody. The place 0 is not used. */
export type Board = string[];
export const START: Board = ["", "w", "", "w", "", "", "", "b", "", "b"];
export const near = (c: number) => {
  const i = ROUND.indexOf(c);
  return i < 0 ? [] : [ROUND[(i + 7) % 8], ROUND[(i + 1) % 8]];
};
export const moved = (b: Board, from: number, to: number): Board => b.map((x, c) => (c === from ? "" : c === to ? b[from] : x));
/** The colours once around the ring, beginning so that equal ones stand first. */
export function colours(b: Board): string {
  const s = ROUND.map((c) => b[c]).join("");
  const all = upTo(4).map((i) => s.slice(i) + s.slice(0, i));
  return all.sort().at(-1)!;
}
/** All four go one place on around the ring, one after another. */
export function onwards(b: Board): Board[] {
  const out: Board[] = [];
  const left = new Set(ROUND.filter((c) => b[c]));
  let now = b;
  while (left.size)
    for (const c of left) {
      const to = near(c)[1];
      if (now[to]) continue;
      now = moved(now, c, to);
      out.push(now);
      left.delete(c);
    }
  return out;
}
export const FIRST = (b: Board) => b[1] === "b" && b[3] === "b" && b[7] === "w" && b[9] === "w";
export const SECOND = (b: Board) => !!b[1] && !!b[3] && b[1] !== b[3] && b[1] === b[9] && b[3] === b[7];
