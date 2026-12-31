/** Moves on words whose letters are walls. m(s, t) is the order of the product of two walls. */
export type Table = Record<string, number>;
export const m = (t: Table, a: string, b: string) => t[a < b ? a + b : b + a];
export const other = (a: string, b: string, n: number) => Array.from({ length: n }, (_, i) => (i % 2 ? b : a)).join("");

export interface Move { at: number; n: number; to: string }
/** All moves: an alternating part with m letters is replaced by the alternating part of the same length that begins with the other letter. With `cancel` also a pair of equal neighbours goes. */
export function moves(t: Table, w: string, cancel = true): Move[] {
  const out: Move[] = [];
  for (let i = 0; i + 1 < w.length; i++) {
    const [a, b] = [w[i], w[i + 1]];
    if (a === b) {
      if (cancel) out.push({ at: i, n: 2, to: "" });
      continue;
    }
    const n = m(t, a, b);
    if (w.slice(i, i + n) === other(a, b, n)) out.push({ at: i, n, to: other(b, a, n) });
  }
  return out;
}
export const done = (w: string, v: Move) => w.slice(0, v.at) + v.to + w.slice(v.at + v.n);

/** Every word that the moves reach, with the number of moves. */
export function reach(t: Table, w: string, cancel = true): Map<string, number> {
  const seen = new Map([[w, 0]]);
  for (const [x, d] of seen) for (const v of moves(t, x, cancel)) if (!seen.has(done(x, v))) seen.set(done(x, v), d + 1);
  return seen;
}
export const SHELF: Table = { "12": 3, "13": 2, "23": 3 };
export const SOLID: Table = { "12": 3, "13": 2, "23": 4 };
