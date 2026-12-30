import { inverse, partner, reduce } from "./words.ts";

/** A reduced word as p·c·p⁻¹, where the first letter of c is not the inverse of its last. */
export const peel = (w: string): [string, string] => {
  let p = "";
  let c = reduce(w);
  while (c.length > 1 && c[0] === partner(c.at(-1)!)) [p, c] = [p + c[0], c.slice(1, -1)];
  return [p, c];
};
/** The shortest t with w = tⁿ for some n > 0, and n. */
export const root = (w: string): { t: string; n: number } => {
  const [p, c] = peel(w);
  if (!c) return { t: "", n: 0 };
  let l = 1;
  while (c.length % l || c.slice(0, l).repeat(c.length / l) !== c) l++;
  return { t: reduce(p + c.slice(0, l) + inverse(p)), n: c.length / l };
};
/** The word t and the exponents i, j with u = tⁱ and v = tʲ, if there are such. */
export const common = (u: string, v: string): { t: string; i: number; j: number } | null => {
  const [a, b] = [root(u), root(v)];
  if (!a.t) return { t: b.t, i: 0, j: b.n };
  if (!b.t) return { t: a.t, i: a.n, j: 0 };
  if (a.t === b.t) return { t: a.t, i: a.n, j: b.n };
  return a.t === inverse(b.t) ? { t: a.t, i: a.n, j: -b.n } : null;
};
/** The word R in u and v, written with a for u and b for v, as a reduced word. */
export const plug = (r: string, u: string, v: string) => {
  const of: Record<string, string> = { a: u, b: v, A: inverse(u), B: inverse(v) };
  return reduce([...r].map((c) => of[c]).join(""));
};
