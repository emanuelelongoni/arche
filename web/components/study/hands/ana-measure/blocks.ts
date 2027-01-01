// A block that in step n = 1, 2, 3, … has the height nᵃ and the width nᵇ and stands on the line, with its left end at 0 or at n.
export interface Block {
  /** The power of n that is its height. */
  a: number;
  /** The power of n that is its width. */
  b: number;
  goes: boolean;
}
export const block = ({ a, b, goes }: Block, n: number) => ({ from: goes ? n : 0, to: (goes ? n : 0) + n ** b, height: n ** a });
// Places in the picture. It ends at the height 5.6; what is higher leaves it at the top.
const fine = (v: number) => Math.round(v * 1000) / 1000;
export const X = (x: number) => fine(40 + Math.min(11, x) * 60);
export const Y = (y: number) => fine(270 - Math.min(7, y) * 48);
/** The block as it is drawn: exactly as wide as it is, however thin, so that it never stands out of the roof. */
export const drawn = (o: { from: number; to: number; height: number }) => ({ x: X(o.from), y: Y(o.height), width: fine(X(o.to) - X(o.from)), height: fine(270 - Y(o.height)) });
/** The place x lies under the block. The right end is left out, and the left end too if it is 0. */
export const over = (k: Block, n: number, x: number) => {
  const { from, to } = block(k, n);
  return x > 0 && x >= from && x < to;
};
/** Where the heights at a place go. `none` for places to the right of 1, if the width never changes. */
export function limit({ a, b, goes }: Block): 0 | 1 | typeof Infinity {
  if (goes || b < 0) return 0;
  return a < 0 ? 0 : a === 0 ? 1 : Infinity;
}
/** The area under the limit: it is 0, or 1 where the block does not change, or infinite. */
export const limitArea = (k: Block) => (limit(k) === 0 ? 0 : k.b === 0 && k.a === 0 ? 1 : Infinity);
export const areas = ({ a, b }: Block) => (a + b < 0 ? 0 : a + b === 0 ? 1 : Infinity);
/** Is the area under the lowest roof over all steps finite? The width is at most n here (b ≤ 1). */
export function roofed({ a, b, goes }: Block) {
  if (goes) return b <= 0 ? a + b < -1 : a < -1;
  return (a <= 0 && b <= 0) || a + b < 0;
}
/**
 * The lowest roof over *all* steps, for places from 0 to `end`: level pieces from left to right. A piece on which the
 * roof is higher than `cap`, or infinite, has the height Infinity. (With b ≤ 1, as everywhere here.)
 */
export function pieces(k: Block, end: number, cap: number): { from: number; to: number; height: number }[] {
  const { a, b, goes } = k;
  const cut = (h: number) => (h > cap ? Infinity : h);
  if (goes) {
    // Only the steps up to `end` reach a place before it.
    const steps = Array.from({ length: Math.floor(end) }, (_, i) => block(k, i + 1));
    const ends = [...new Set([0, end, ...steps.flatMap((o) => [o.from, o.to])])].filter((x) => x <= end).sort((x, y) => x - y);
    return ends.slice(1).map((to, i) => ({ from: ends[i], to, height: cut(Math.max(0, ...steps.filter((o) => o.from <= ends[i] && o.to >= to).map((o) => o.height))) }));
  }
  if (b > 0) {
    if (a >= 0) return [{ from: 0, to: end, height: a > 0 ? Infinity : 1 }];
    // The first step that reaches a place is the highest one there.
    const out: { from: number; to: number; height: number }[] = [];
    for (let n = 1, from = 0; from < end; n++) {
      const to = Math.min(end, n ** b);
      if (to > from) out.push({ from, to, height: n ** a });
      from = to;
    }
    return out;
  }
  const rest = { from: 1, to: end, height: 0 };
  if (b === 0) return [{ from: 0, to: 1, height: a > 0 ? Infinity : 1 }, rest];
  if (a <= 0) return [{ from: 0, to: 1, height: 1 }, rest];
  // Higher and higher towards 0: the last step that still reaches a place is the highest one there.
  const out = [rest];
  let n = 1;
  for (; n ** a <= cap; n++) out.unshift({ from: (n + 1) ** b, to: n ** b, height: n ** a });
  return [{ from: 0, to: n ** b, height: Infinity }, ...out];
}
/** The height of the lowest roof over the steps up to N, at the place x. */
export function roof(k: Block, x: number, N: number) {
  let h = 0;
  for (let n = 1; n <= N; n++) if (over(k, n, x)) h = Math.max(h, n ** k.a);
  return h;
}
