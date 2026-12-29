// Sheets of paper with whole sides: p is the long side, q the short one, as in the text. So p >= q > 0.

export interface Sheet {
  p: number;
  q: number;
}
/** The number that only changes its sign. For p >= q > 0 it is positive if the sheet is too long, and negative if it is too short. */
export const off = ({ p, q }: Sheet) => p * p - 2 * q * q;
/** A square of the side q next to the short side, and then one of the side p + q on the new long side. */
export const grow = ({ p, q }: Sheet): Sheet => ({ p: p + 2 * q, q: p + q });
/** The way back: two squares are cut off. Null where there is no room for the second, where nothing would be left,
 * and where the piece that is left would be longer the other way, which is for 3q/2 < p < 2q. */
export const cut = ({ p, q }: Sheet): Sheet | null => (q < p && 2 * p <= 3 * q ? { p: 2 * q - p, q: p - q } : null);
/** Everything that comes from a sheet by cutting, the smallest first, and by growing `times` times. */
export function family(s: Sheet, times: number): { all: Sheet[]; own: number } {
  const all = [s];
  for (let c = cut(s); c; c = cut(c)) all.unshift(c);
  const own = all.length - 1;
  for (let i = 0; i < times; i++) all.push(grow(all.at(-1)!));
  return { all, own };
}
const gcd = (a: number, b: number): number => (b ? gcd(b, a % b) : a);
/** The step from r = p/q to (2r + 2)/(r + 2), for every fraction r >= 0. For the ratio of a sheet it is growing and then
 * halving. For r > 0 it comes closer to the border and stays on its side, and 0 goes to 1. */
export function closer({ p, q }: Sheet): Sheet {
  const [a, b] = [2 * p + 2 * q, p + 2 * q];
  return { p: a / gcd(a, b), q: b / gcd(a, b) };
}
