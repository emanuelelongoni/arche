// Ways to put brackets. A leaf is the number of its factor; a product is a pair.

export type Tree = number | [Tree, Tree];
/** The number of factors. */
export const factors = (t: Tree): number => (typeof t === "number" ? 1 : factors(t[0]) + factors(t[1]));
/** All ways for the factors from i to j - 1. The first is the one that multiplies from the left. */
export function ways(j: number, i = 0): Tree[] {
  if (j - i === 1) return [i];
  const out: Tree[] = [];
  for (let k = j - 1; k > i; k--) for (const l of ways(k, i)) for (const r of ways(j, k)) out.push([l, r]);
  return out;
}
const last = (t: Tree): number => (typeof t === "number" ? t : last(t[1]));
/** One use of the law on the product whose sign stands after factor `at`: from x(yz) to (xy)z. Null if there is no such place. */
export function move(t: Tree, at: number): { tree: Tree; x: Tree; y: Tree; z: Tree } | null {
  if (typeof t === "number") return null;
  const [l, r] = t;
  if (last(l) === at) return typeof r === "number" ? null : { tree: [[l, r[0]], r[1]], x: l, y: r[0], z: r[1] };
  const inside = move(at < last(l) ? l : r, at);
  return inside && { ...inside, tree: at < last(l) ? [inside.tree, r] : [l, inside.tree] };
}
/** Every product: the factor after which its sign stands, how many factors it has, and the signs of its two parts, if they are products. */
export function nodes(t: Tree): { at: number; size: number; parts: [number, number]; open: boolean }[] {
  if (typeof t === "number") return [];
  const [l, r] = t;
  // A part that is a single factor i is given as −1 − i.
  const sign = (s: Tree) => (typeof s === "number" ? -1 - s : last(s[0]));
  return [...nodes(l), { at: last(l), size: factors(t), parts: [sign(l), sign(r)], open: typeof r !== "number" }, ...nodes(r)];
}
export const written = (t: Tree, name: (i: number) => string, sign = "", outer = true): string =>
  typeof t === "number" ? name(t) : `${outer ? "" : "("}${written(t[0], name, sign, false)}${sign}${written(t[1], name, sign, false)}${outer ? "" : ")"}`;
export const subtract = (t: Tree, v: number[]): number => (typeof t === "number" ? v[t] : subtract(t[0], v) - subtract(t[1], v));
