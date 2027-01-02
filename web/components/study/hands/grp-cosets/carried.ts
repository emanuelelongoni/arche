import { all, conj, cut, generated, inside, same, sorted, type Group } from "./groups.ts";

// What conjugation does to a subgroup, and to a set.

export const image = (g: Group, a: number, s: number[]) => sorted(s.map((x) => conj(g, a, x)));
/** The elements that carry H to itself, and those that move no element of H. */
export const normaliser = (g: Group, h: number[]) => all(g).filter((a) => same(image(g, a, h), h));
export const centraliser = (g: Group, s: number[]) => all(g).filter((a) => s.every((x) => g.t[a][x] === g.t[x][a]));
export const classes = (g: Group) => cut(g, (x) => sorted(all(g).map((a) => conj(g, a, x)))).sort((a, b) => a.length - b.length || a[0] - b[0]);
export const conjugates = (g: Group, s: number[]) => sorted(all(g).flatMap((a) => image(g, a, s)));
export const closure = (g: Group, s: number[]) => generated(g, conjugates(g, s));
/** The checks tst⁻¹ for t in T and s in S, with those that lead out of N = ⟨S⟩ first. */
export function checks(g: Group, t: number[], s: number[]) {
  const n = generated(g, s);
  const of = t.flatMap((a) => s.map((x) => ({ a, x, to: conj(g, a, x), out: !n.includes(conj(g, a, x)) })));
  return { n, of, out: of.filter((c) => c.out) };
}
/** Whether a set of elements commute with each other. */
export const commuting = (g: Group, s: number[]) => inside(s, centraliser(g, s));
