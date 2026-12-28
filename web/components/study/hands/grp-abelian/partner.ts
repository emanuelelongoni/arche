/* All subgroups of Z/m × Z/n, and the map that turns them upside down. Vectors are columns, as in the text. */
import { gcd } from "../numbers.ts";
import { primes } from "./abelian.ts";
import { inside, standard, type Point } from "./plane.ts";

/** The lattice above a subgroup, with the basis (e, 0), (a, d). */
export type Sub = { e: number; d: number; a: number };
export const columnsOf = ({ e, d, a }: Sub): [Point, Point] => [[e, 0], [a, d]];
const divisors = (n: number) => Array.from({ length: n }, (_, i) => i + 1).filter((d) => n % d === 0);

export const subgroups = (m: number, n: number): Sub[] =>
  divisors(n).flatMap((d) => divisors(m).flatMap((e) => Array.from({ length: e }, (_, a) => ({ e, d, a })).filter(({ a }) => ((n / d) * a) % e === 0)));

/** The right factor B of C = AB, by rows. */
export const right = (m: number, n: number, { e, d, a }: Sub): [Point, Point] => [
  [m / e, a ? (-a * n) / (e * d) : 0],
  [0, n / d],
];
/** The partner belongs to C = BᵀAᵀ. The columns of Bᵀ are the rows of B. */
export const partner = (m: number, n: number, h: Sub): Sub => standard(...right(m, n, h));
export const order = (m: number, n: number, { e, d }: Sub) => (m * n) / (e * d);
export const contains = (big: Sub, small: Sub) => columnsOf(small).every((v) => inside(...columnsOf(big), v));
/** The two orders of cyclic factors of ℤ² divided by the columns or the rows of a matrix, the smaller one first. */
export function pair([[a, b], [c, d]]: [Point, Point]): Point {
  const g = gcd(gcd(a, b), gcd(c, d));
  return [g, Math.abs(a * d - b * c) / g];
}

const weight = (n: number) => primes(n).reduce((s, [, k]) => s + k, 0);

/** Rows by the number of prime factors of the order, from the trivial subgroup upwards; the upper rows stand as their partners do. */
export function rows(m: number, n: number) {
  const all = subgroups(m, n);
  const key = (h: Sub) => `${h.e},${h.d},${h.a}`;
  const top = weight(m * n);
  const out: Sub[][] = Array.from({ length: top + 1 }, () => []);
  for (const h of all) out[weight(order(m, n, h))].push(h);
  const links = (h: Sub) => all.filter((g) => contains(g, h) || contains(h, g)).length;
  for (const r of out) {
    r.sort((g, h) => order(m, n, g) - order(m, n, h));
    // A subgroup that meets more of the others than its neighbours do stands in the middle.
    const most = Math.max(...r.map(links));
    const hubs = r.filter((h) => links(h) === most);
    if (hubs.length === 1) {
      r.splice(r.indexOf(hubs[0]), 1);
      r.splice(r.length >> 1, 0, hubs[0]);
    }
  }
  for (let l = 0; 2 * l < top; l++) {
    const at = new Map(out[l].map((h, i) => [key(partner(m, n, h)), i]));
    out[top - l].sort((g, h) => at.get(key(g))! - at.get(key(h))!);
  }
  return { rows: out, key };
}
