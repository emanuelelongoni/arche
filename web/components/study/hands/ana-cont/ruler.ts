// The ruler with a mark of height 1/q over every fraction p/q in lowest terms.

const gcd = (a: number, b: number): number => (b ? gcd(b, a % b) : Math.abs(a));
export interface Mark {
  p: number;
  q: number;
}
/** Marks strictly inside the window (c - d, c + d), the highest first, until there are at least `count` of them, all marks of one height together. If the middle is a fraction itself, it is given as `own`: it is left out, and the ends are compared in whole numbers, since `d` is a power of 2. */
export function marks(c: number, d: number, count: number, own?: Mark): Mark[] {
  const out: Mark[] = [];
  const inside = (p: number, q: number) => (own ? Math.abs(p * own.q - own.p * q) < d * own.q * q : p / q > c - d && p / q < c + d);
  for (let q = 1; out.length < count && q < 1e6; q++)
    for (let p = Math.floor((c - d) * q); p <= Math.ceil((c + d) * q); p++) {
      if (!inside(p, q) || gcd(p, q) !== 1 || (own && own.p === p && own.q === q)) continue;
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
