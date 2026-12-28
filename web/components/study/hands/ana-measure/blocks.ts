// A block that in step n = 1, 2, 3, … has the height nᵃ and the width nᵇ and stands on the line, with its left end at 0 or at n.
export interface Block {
  /** The power of n that is its height. */
  a: number;
  /** The power of n that is its width. */
  b: number;
  goes: boolean;
}
export const block = ({ a, b, goes }: Block, n: number) => ({ from: goes ? n : 0, to: (goes ? n : 0) + n ** b, height: n ** a });
/** The place x lies under the block. The left end 0 is left out, so that the place is always to the right of it. */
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
/** The height of the lowest roof over the steps up to N, at the place x. */
export function roof(k: Block, x: number, N: number) {
  let h = 0;
  for (let n = 1; n <= N; n++) if (over(k, n, x)) h = Math.max(h, n ** k.a);
  return h;
}
