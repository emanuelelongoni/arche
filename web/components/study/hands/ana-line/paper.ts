// Sheets of paper with whole sides: p is the long side, q the short one, as in the text.

export interface Sheet {
  p: number;
  q: number;
}
/** The number that only changes its sign. */
export const off = ({ p, q }: Sheet) => p * p - 2 * q * q;
/** A square on the short side, and then one on the new long side. */
export const grow = ({ p, q }: Sheet): Sheet => ({ p: p + 2 * q, q: p + q });
/** Two squares are cut off, or null where there is no room for the second, or nothing would be left. */
export const cut = ({ p, q }: Sheet): Sheet | null => (q < p && p < 2 * q ? { p: 2 * q - p, q: p - q } : null);
/** Everything that comes from a sheet by cutting, the smallest first, and by growing `times` times. */
export function family(s: Sheet, times: number): { all: Sheet[]; own: number } {
  const all = [s];
  for (let c = cut(s); c; c = cut(c)) all.unshift(c);
  const own = all.length - 1;
  for (let i = 0; i < times; i++) all.push(grow(all.at(-1)!));
  return { all, own };
}
const gcd = (a: number, b: number): number => (b ? gcd(b, a % b) : a);
/** First grown and then halved: r goes to (2r + 2)/(r + 2). It comes closer to the border and stays on its side. */
export function closer({ p, q }: Sheet): Sheet {
  const [a, b] = [2 * p + 2 * q, p + 2 * q];
  return { p: a / gcd(a, b), q: b / gcd(a, b) };
}
