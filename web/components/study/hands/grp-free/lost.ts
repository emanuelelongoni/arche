import { partner } from "./words.ts";

/** Permutations of 0, 1, 2, …; p[i] is the image of i. */
export type Perm = readonly number[];
export const mul = (p: Perm, q: Perm): Perm => q.map((i) => p[i]);
export const inv = (p: Perm): Perm => p.map((_, i) => p.indexOf(i));
export const span = (gens: Perm[]): Perm[] => {
  const all: Perm[] = [gens[0].map((_, i) => i)];
  for (let i = 0; i < all.length; i++) for (const g of gens) if (!all.some((p) => String(p) === String(mul(g, all[i])))) all.push(mul(g, all[i]));
  return all;
};
export const cycles = (p: Perm) => {
  const seen = new Set<number>();
  const out = p.map((_, i) => {
    let c = "";
    for (let j = i; !seen.has(j); j = p[j]) (seen.add(j), (c += j + 1));
    return c.length > 1 ? `(${[...c].join(" ")})` : "";
  });
  return out.join("") || "e";
};
export const GROUPS = [
  { name: "S₃", all: span([[1, 2, 0], [1, 0, 2]]) },
  { name: "D₄", all: span([[1, 2, 3, 0], [0, 3, 2, 1]]) },
  { name: "A₄", all: span([[1, 2, 0, 3], [1, 0, 3, 2]]) },
];
export const at = (w: string, a: Perm, b: Perm): Perm => {
  const of: Record<string, Perm> = { a, b, A: inv(a), B: inv(b) };
  return [...w].reduce<Perm>((g, c) => mul(g, of[c]), a.map((_, i) => i));
};
/** For the pair number i·n + j the number of the new pair. */
export const table = (all: Perm[], x: string, y: string): number[] => {
  const no = new Map(all.map((p, i) => [String(p), i]));
  return all.flatMap((g) => all.map((h) => no.get(String(at(x, g, h)))! * all.length + no.get(String(at(y, g, h)))!));
};
/** What a word becomes if one puts the word x for a and y for b. */
export const put = (w: string, x: string, y: string) => {
  const back = (v: string) => [...v].reverse().map(partner).join("");
  return [...w].map((c) => ({ a: x, b: y, A: back(x), B: back(y) })[c]).join("");
};
