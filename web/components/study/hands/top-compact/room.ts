/** Three coverings of a part of [0, 1] by open sets, one set for each point. */
export type Covering = { zero: boolean; thin: boolean };
/** The set of the point c, as the numbers strictly between two ends (cut off at 1; the set of 0 contains 0). */
export const ofPoint = ({ thin }: Covering, c: number): [number, number] => (c === 0 ? [-1, 0.1] : [thin ? c / 2 : 0, 2 * c]);
/** The same for the sets of the points c > 0 alone, in the space that contains 0 if the sets are those of the opening. */
const own = (thin: boolean, y: number) => (y > 0 ? (thin ? Math.max(0.6 * y, y - 0.25) : y) : 0);
/** The least upper bound of all margins of y, over all sets of the covering. Without 0 the set of 1 of the opening is the whole space, so there every number is a margin. */
export const room = ({ zero, thin }: Covering, y: number) => {
  if (!zero && !thin) return Infinity;
  return zero ? Math.max(own(thin, y), 0.1 - y) : own(thin, y);
};
/** The point whose set gives y the most room. For the thin sets only for y ≤ 5/8, and the window ends at 0.4: beyond 5/8 no set attains the least upper bound. */
export const helper = (k: Covering, y: number) => (k.zero && 0.1 - y >= own(k.thin, y) ? 0 : k.thin && y <= 0.625 ? 0.8 * y : 1);
