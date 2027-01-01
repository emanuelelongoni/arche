// The maps x ↦ s·x from the residues modulo m to the residues modulo n.

import { gcd, mod, upTo, type Group, size } from "../grp-foundations/groups.ts";

/** Whether the rule gives one value for each residue: a full turn on the left must be full turns on the right. */
export const fits = (m: number, n: number, s: number) => (m * s) % n === 0;
/** All s from 0 to n − 1 for which it does. */
export const allowed = (m: number, n: number) => upTo(n).filter((s) => fits(m, n, s));
/** The elements with a common value, value by value, beginning with the kernel. */
export function fibres(m: number, n: number, s: number) {
  const out = new Map<number, number[]>();
  for (const x of upTo(m)) out.set(mod(s * x, n), [...(out.get(mod(s * x, n)) ?? []), x]);
  return [...out].map(([value, from]) => ({ value, from }));
}
/** The subgroup with d elements of the residues modulo n, if d divides n. */
export const part = (n: number, d: number) => upTo(d).map((i) => (i * n) / d);

/** All pairs a, b for which f(ab) = f(a)f(b), where f is given by the list of its values. */
export const respected = (g: Group, h: Group, f: number[]) => upTo(size(g)).flatMap((a) => upTo(size(g)).filter((b) => f[g.times(a, b)] === h.times(f[a], f[b])).map((b): [number, number] => [a, b]));
/** Largest number s that is allowed and not larger than the given one. */
export const nearest = (m: number, n: number, s: number) => {
  const step = n / gcd(m, n);
  return Math.floor(Math.min(s, n - 1) / step) * step;
};
