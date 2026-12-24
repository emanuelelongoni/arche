// Permutations of 1 … n as the lists of their images, counted from 0. Products are composed from right to left.
export type Perm = number[];

export const mul = (a: Perm, b: Perm): Perm => b.map((x) => a[x]);
export const identity = (n: number): Perm => [...Array(n).keys()];
export const same = (a: Perm, b: Perm) => a.join() === b.join();
export const has = (S: Perm[], g: Perm) => S.some((s) => same(s, g));
export const power = (g: Perm, n: number) => Array.from({ length: n }).reduce<Perm>((r) => mul(g, r), identity(g.length));

function cycles(p: Perm): number[][] {
  const seen = new Set<number>();
  return p.flatMap((_, i) => {
    const c: number[] = [];
    for (let j = i; !seen.has(j); j = p[j]) {
      seen.add(j);
      c.push(j + 1);
    }
    return c.length > 1 ? [c] : [];
  });
}
export const permText = (p: Perm) => cycles(p).map((c) => `(${c.join(" ")})`).join("") || "e";
export const permTex = (p: Perm) => cycles(p).map((c) => `(${c.join("\\,")})`).join("") || "e";

const inOrder = (S: Perm[]) => [...S].sort((a, b) => cycles(a).flat().length - cycles(b).flat().length || permText(a).localeCompare(permText(b)));

function generated(gens: Perm[], n: number): Perm[] {
  const out = [identity(n)];
  for (let i = 0; i < out.length; i++) for (const s of gens) if (!has(out, mul(s, out[i]))) out.push(mul(s, out[i]));
  return inOrder(out);
}
/** All permutations of n things. */
export const symmetric = (n: number) => n < 2 ? [identity(n)] : generated([mul(identity(n), [1, 0, ...identity(n).slice(2)]), [...identity(n).slice(1), 0]], n);

/** The subgroups that two elements generate. In the symmetric groups on three and four things those are all of them. */
export function subgroups(G: Perm[]): Perm[][] {
  const by = new Map<string, Perm[]>();
  for (const a of G)
    for (const b of G) {
      const H = generated([a, b], a.length);
      by.set(H.map(String).sort().join("|"), H);
    }
  return [...by.values()].sort((a, b) => a.length - b.length);
}
