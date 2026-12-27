// The ruler with a mark of height 1/q over every fraction p/q in lowest terms.

const gcd = (a: number, b: number): number => (b ? gcd(b, a % b) : Math.abs(a));
export interface Mark {
  p: number;
  q: number;
}
/** Marks strictly inside the window (c - d, c + d), the highest first, until there are at least `count` of them, all marks of one height together. `not` is left out. */
export function marks(c: number, d: number, count: number, not?: Mark): Mark[] {
  const out: Mark[] = [];
  for (let q = 1; out.length < count && q < 1e6; q++)
    for (let p = Math.floor((c - d) * q) + 1; p < (c + d) * q; p++) {
      if (p / q <= c - d || gcd(p, q) !== 1 || (not && not.p === p && not.q === q)) continue;
      out.push({ p, q });
    }
  return out;
}
export const PLACES: { name: string; x: number }[] = [
  { name: "√2", x: Math.SQRT2 },
  { name: "π", x: Math.PI },
  { name: "(1 + √5)/2", x: (1 + Math.sqrt(5)) / 2 },
];
/** The mark that a fraction carries, in lowest terms. */
export const lowest = (p: number, q: number): Mark => ({ p: p / gcd(p, q), q: q / gcd(p, q) });
