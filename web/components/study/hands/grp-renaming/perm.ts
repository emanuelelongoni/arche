/** Permutations of the points 0 to n − 1, as lists: point i goes to p[i]. In a product the right factor acts first. */
export type Perm = number[];

export const mul = (p: Perm, q: Perm): Perm => q.map((i) => p[i]);
export const inv = (p: Perm): Perm => p.reduce((r, v, i) => ((r[v] = i), r), [] as number[]);
export const id = (n: number): Perm => Array.from({ length: n }, (_, i) => i);
/** The permutation with the cycles given. */
export const perm = (n: number, ...cycles: number[][]): Perm => {
  const p = id(n);
  for (const c of cycles) c.forEach((a, k) => (p[a] = c[(k + 1) % c.length]));
  return p;
};
export const conj = (g: Perm, x: Perm): Perm => mul(mul(g, x), inv(g));
export const same = (p: Perm, q: Perm) => p.every((v, i) => v === q[i]);
/** g x g⁻¹ x⁻¹ */
export const commutator = (g: Perm, x: Perm): Perm => mul(conj(g, x), inv(x));

/** The cycles, each from its smallest point; without the points that stay, unless they are asked for. */
export function cycles(p: Perm, all = false): number[][] {
  const seen = new Set<number>();
  const out: number[][] = [];
  p.forEach((_, i) => {
    if (seen.has(i)) return;
    const c: number[] = [];
    for (let j = i; !seen.has(j); j = p[j]) seen.add(j), c.push(j);
    if (all || c.length > 1) out.push(c);
  });
  return out;
}
export const odd = (p: Perm) => cycles(p).filter((c) => c.length % 2 === 0).length % 2 === 1;
/** In cycles, with the points counted from 1. */
export const show = (p: Perm) =>
  cycles(p)
    .map((c) => `(${c.map((i) => i + 1).join(" ")})`)
    .join("") || "e";
