// Small groups as permutations of few points, their classes, and which unions of classes are subgroups.
import { after, exchanged, inverse, order, reached, renamed, shape, upTo, written, type Perm } from "../grp-permutations/perm.ts";

/** The maps x ↦ cx + k of the remainders modulo the prime p. */
export const affine = (p: number, c: number, k: number): Perm => upTo(p).map((x) => (c * x + k) % p);
/** The class of x ↦ cx + k in the group of these maps with the factors H: pairs of a factor and a shift. */
export function classOf(p: number, H: number[], c: number, k: number): [number, number][] {
  if (c !== 1) return upTo(p).map((x) => [c, x]);
  return k ? H.map((h) => [1, (h * k) % p] as [number, number]).sort((a, b) => a[1] - b[1]) : [[1, 0]];
}
/** The one point that x ↦ cx + k leaves in its place, for a factor other than 1. */
export const stays = (p: number, c: number, k: number) => upTo(p).find((x) => (c * x + k) % p === x)!;

/** The eight points 0, …, 6 and ∞, which is number 7: z + 1, 2z and −1/z. And the seven points of the plane, in the order of the text. */
export const EIGHT: Record<string, Perm> = {
  t: [1, 2, 3, 4, 5, 6, 0, 7],
  m: [0, 2, 4, 6, 1, 3, 5, 7],
  w: upTo(8).map((z) => (z === 7 ? 0 : z === 0 ? 7 : upTo(7).find((x) => (x * z) % 7 === 6)!)),
};
export const SEVEN: Record<string, Perm> = { t: [1, 2, 3, 4, 5, 6, 0], m: [0, 2, 4, 6, 1, 3, 5], w: [0, 2, 1, 6, 4, 5, 3] };

export interface Sorted {
  /** The elements of each class, the class of the identity first. */
  classes: Perm[][];
  of: Map<string, number>;
}
export function sorted(gens: Perm[]): Sorted {
  const all = reached(upTo(gens[0].length), gens.map((g) => (x: Perm) => after(g, x)), (x) => x.join());
  const of = new Map<string, number>();
  const classes: Perm[][] = [];
  for (const g of all) {
    if (of.has(g.join())) continue;
    const c = reached(g, gens.map((h) => (x: Perm) => renamed(h, x)), (x) => x.join()).sort((a, b) => (written(a) < written(b) ? -1 : 1));
    c.forEach((x) => of.set(x.join(), classes.length));
    classes.push(c);
  }
  const by = upTo(classes.length).sort((a, b) => classes[a].length - classes[b].length || order(classes[a][0]) - order(classes[b][0]) || shape(classes[a][0]).length - shape(classes[b][0]).length);
  const to = inverse(by);
  of.forEach((c, x) => of.set(x, to[c]));
  return { classes: by.map((i) => classes[i]), of };
}
/** Two elements of the union whose product lies outside, or nothing if the union is a subgroup. */
export function leak(g: Sorted, chosen: Set<number>): [Perm, Perm] | null {
  // It is enough to take one element from each class as the first factor: conjugating a product keeps it outside.
  for (const i of chosen) for (const j of chosen) for (const b of g.classes[j]) if (!chosen.has(g.of.get(after(g.classes[i][0], b).join())!)) return [g.classes[i][0], b];
  return null;
}
const swap = (n: number, a: number, b: number) => exchanged(upTo(n), a, b);
export const GROUPS = {
  s5: () => sorted([swap(5, 0, 1), [1, 2, 3, 4, 0]]),
  a5: () => sorted([[1, 2, 0, 3, 4], [1, 2, 3, 4, 0]]),
  f20: () => sorted([affine(5, 1, 1), affine(5, 2, 0)]),
  psl: () => sorted(Object.values(EIGHT)),
};
