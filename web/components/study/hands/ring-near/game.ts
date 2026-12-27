// The ideal I of 2 and 1 + √−5 among the numbers x + y√−5: these are the numbers with x and y both even or both odd.
import { mirror, mod, norm, primesTo, times, type Num, type Ring } from "../ring-quadratic/ring.ts";

export const R5: Ring = { t: 0, k: 5, sign: "√−5" };
export const inI = ([x, y]: Num) => mod(x - y, 2) === 0;
const gcd = (a: number, b: number): number => (b ? gcd(b, a % b) : Math.abs(a));

/** The set of all whole combinations of some points of the grid: a basis (n, 0), (s, d), or fewer. */
export function lattice(points: Num[]) {
  let [s, d, n] = [0, 0, 0];
  for (let [x, y] of points) {
    while (y) {
      const q = Math.floor(d / y);
      [s, d, x, y] = [x, y, s - q * x, d - q * y];
    }
    n = gcd(n, x);
  }
  if (d < 0) [s, d] = [-s, -d];
  return { n, s: n ? mod(s, n) : s, d };
}
/** The ideal of some numbers. */
export const ideal = (all: Num[]) => lattice(all.flatMap((z) => [z, times(R5, [0, 1], z)]));
export const holds = ({ n, s, d }: ReturnType<typeof lattice>, [x, y]: Num) => {
  if (!d) return !y && (n ? x % n === 0 : !x);
  if (y % d) return false;
  const left = x - (y / d) * s;
  return n ? left % n === 0 : !left;
};
/** Together they are all of I exactly if the ideal has the index 2 in the ring. */
export const index = (all: Num[]) => {
  const { n, d } = ideal(all);
  return n * d;
};
export const wins = (a: Num, b: Num) => inI(a) && inI(b) && index([a, b]) === 2;
/** A smallest answer to a ≠ 0. */
export function answer(a: Num): Num {
  for (let size = 0; ; size++) {
    const found: Num[] = [];
    for (let y = 0; y <= size; y++) for (let x = -size; x <= size; x++) if ((x || y) && Math.max(Math.abs(x), y) === size && wins(a, [x, y])) found.push([x, y]);
    if (found.length) return found.sort((p, q) => norm(R5, p) - norm(R5, q) || q[0] - p[0])[0];
  }
}
/** The points at which every number of the ideal of a and b is worse than it must be: the maximal ideals P with a and b in P·I. */
export function failing(a: Num, b: Num) {
  const out: string[] = [];
  const g = gcd(norm(R5, a), norm(R5, b)) || Math.max(norm(R5, a), norm(R5, b));
  for (const p of primesTo(Math.max(2, g)))
    for (let r = 0; r < p; r++) {
      if ((r * r + 5) % p) continue;
      const P: Num[] = [[p, 0], [r, 1]];
      const PI = ideal(P.flatMap((u) => [times(R5, u, [2, 0]), times(R5, u, [1, 1])]));
      if (holds(PI, a) && holds(PI, b)) out.push(`(${p}, ${r ? `${r} + ` : ""}√−5)`);
    }
  return out;
}
export { mirror, norm };
