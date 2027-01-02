// Sylow subgroups of small groups, and what a group or one of its subgroups does to them.
import { type Group, type Subset, conjugate, elements, meet, mul, order, same, sorted, subgroups, upTo } from "../grp-shared/groups.ts";

export const divisors = (n: number) => upTo(n).map((i) => i + 1).filter((d) => n % d === 0);
export const primesOf = (n: number) => divisors(n).filter((d) => d > 1 && divisors(d).length === 2);
/** The largest power of p that divides n. */
export const fullPower = (n: number, p: number): number => (n % p ? 1 : p * fullPower(n / p, p));

const known = new WeakMap<Group, Map<number, Subset[]>>();
/** All Sylow p-subgroups. */
export function sylows(g: Group, p: number): Subset[] {
  const mine = known.get(g) ?? known.set(g, new Map()).get(g)!;
  return mine.get(p) ?? mine.set(p, subgroups(g).filter((h) => h.length === fullPower(order(g), p))).get(p)!;
}
/** The Sylow p-subgroups of a subgroup h. Each of them is the part of h in a Sylow subgroup of the group. */
export const sylowsIn = (g: Group, h: Subset, p: number) => different(sylows(g, p).map((s) => meet(s, h)).filter((q) => q.length === fullPower(h.length, p)));
export const different = (sets: Subset[]) => sets.filter((s, i) => sets.findIndex((t) => same(s, t)) === i);
/** The orbits of some subsets, told by their numbers, under conjugation by the elements of `by`. */
export function orbitsOf(g: Group, sets: Subset[], by: Subset): number[][] {
  const seen = new Set<number>();
  return sets.flatMap((s, i) => {
    if (seen.has(i)) return [];
    const mine = sorted(by.map((a) => sets.findIndex((t) => same(t, conjugate(g, a, s)))));
    mine.forEach((j) => seen.add(j));
    return [mine];
  });
}

/** The elements a with aS = S. */
export const keeps = (g: Group, s: Subset) => elements(g).filter((a) => s.every((x) => s.includes(mul(g, a, x))));
/** s, cut into the sets Hx for its stabiliser H. */
export function pieces(g: Group, s: Subset): Subset[] {
  const h = keeps(g, s);
  return different(s.map((x) => sorted(h.map((a) => mul(g, a, x)))));
}
/** How many orbits of each size the subsets of k elements make under translation: pairs of a size and a number. */
export function translationOrbits(g: Group, k: number): [number, number][] {
  const n = order(g);
  const to = elements(g).map((a) => elements(g).map((x) => mul(g, a, x)));
  const seen = new Set<number>();
  const found = new Map<number, number>();
  const visit = (from: number, left: number, bits: number, set: number[]) => {
    if (left) {
      for (let x = from; x <= n - left; x++) visit(x + 1, left - 1, bits | (1 << x), [...set, x]);
      return;
    }
    if (seen.has(bits)) return;
    const orbit = new Set(to.map((row) => set.reduce((b, x) => b | (1 << row[x]), 0)));
    orbit.forEach((b) => seen.add(b));
    found.set(orbit.size, (found.get(orbit.size) ?? 0) + 1);
  };
  visit(0, k, 0, []);
  return [...found].sort((a, b) => a[0] - b[0]);
}
