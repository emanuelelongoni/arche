import { all, conj, cut, order, size, sorted, type Group } from "../grp-cosets/groups.ts";
import { extend, homs, twisted } from "./builds.ts";

// What can be read from groups that are put together from two parts.

/** How many elements have each order, as pairs [order, number]. */
export function tally(g: Group): [number, number][] {
  const o = all(g).map((x) => order(g, x));
  return sorted(o).map((k) => [k, o.filter((v) => v === k).length]);
}
/** The powers of t modulo n, in their natural order. */
export function powers(t: number, n: number): number[] {
  const out = [1 % n];
  while (!out.includes((out.at(-1)! * t) % n)) out.push((out.at(-1)! * t) % n);
  return sorted(out);
}
/** The elements that commute with x. */
export const commuting = (g: Group, x: number) => all(g).filter((a) => g.t[a][x] === g.t[x][a]);
export const centre = (g: Group) => all(g).filter((x) => commuting(g, x).length === size(g));
export const classOf = (g: Group, x: number) => sorted(all(g).map((a) => conj(g, a, x)));
export const classSizes = (g: Group) => cut(g, (x) => classOf(g, x)).map((c) => c.length).sort((a, b) => a - b);
/** The first pair a, b with σ(ab) ≠ σ(a)σ(b), or null if the rearrangement σ is an automorphism. */
export function breaks(g: Group, s: number[]): [number, number] | null {
  for (const a of all(g)) for (const b of all(g)) if (s[g.t[a][b]] !== g.t[s[a]][s[b]]) return [a, b];
  return null;
}
export const automorphisms = (g: Group) => homs(g, g).filter((f) => new Set(f).size === size(g));
export const factorial = (n: number): number => (n < 2 ? 1 : n * factorial(n - 1));
/** What two elements r and t generate, if they satisfy trt⁻¹ = r⁻¹, and r has order four, and t² is r² or e. */
export function relations(g: Group, r: number, t: number): "quaternion" | "square" | null {
  const back = conj(g, t, r) === g.t[g.t[r][r]][r] && order(g, r) === 4;
  const [r2, t2] = [g.t[r][r], g.t[t][t]];
  return !back ? null : t2 === r2 ? "quaternion" : t2 === 0 && t !== r2 ? "square" : null;
}
/** The homomorphism from Cₙ × Cₘ to the group P that sends the generators to x and y, as the list of its values, or null. */
export const sending = (p: Group, n: number, x: number, y: number) => extend(p, p, [1, n].filter((v) => v < size(p)), [x, y]);
/** Which part of the numbers t give the same powers, so that the groups are isomorphic. */
export const sameImage = (n: number, ts: number[]) => ts.reduce<number[][]>((c, t) => (c.some((p) => powers(p[0], n).join() === powers(t, n).join()) ? c.map((p) => (powers(p[0], n).join() === powers(t, n).join() ? [...p, t] : p)) : [...c, [t]]), []);
export const tallies = (n: number, m: number, ts: number[]) => ts.map((t) => tally(twisted(n, m, t)));
