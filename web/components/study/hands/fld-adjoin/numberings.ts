/* All ways to number the roots of a polynomial, sorted into islands: two numberings lie on one island if the roots satisfy the same rational equations in both.
   The roots are 0, 1, …; a numbering is a list `at` in which the root at[i] has the number i + 1. An automorphism s sends the numbering `at` to i ↦ s(at[i]). */
export type Perm = number[];

const c = (deg: number, r: number): [number, number] => [r * Math.cos((deg * Math.PI) / 180), r * Math.sin((deg * Math.PI) / 180)];
/** `group` generates the automorphisms over ℚ, as permutations of the roots (the reasons are in claim m9 in mathematics.yaml of the reading); `law` holds exactly on the island of 0, 1, 2, …; `at` are the places of the roots. */
export const EXAMPLES: { name: [string, number, string]; places: [number, number][]; group: Perm[]; law: string }[] = [
  { name: ["X", 3, " − 2"], places: [c(0, 1), c(120, 1), c(240, 1)], group: [[1, 2, 0], [0, 2, 1]], law: "" },
  { name: ["X", 3, " − 3X + 1"], places: [[1.53209, 0], [0.3473, 0], [-1.87939, 0]], group: [[1, 2, 0]], law: "x₂ = x₁² − 2" },
  { name: ["X", 3, " − X"], places: [[-1, 0], [0, 0], [1, 0]], group: [], law: "x₁ = −1 and x₂ = 0" },
  { name: ["X", 4, " − 2"], places: [c(0, 1), c(90, 1), c(180, 1), c(270, 1)], group: [[1, 2, 3, 0], [0, 3, 2, 1]], law: "x₁ + x₃ = 0" },
  { name: ["X", 4, " + 1"], places: [c(45, 1), c(135, 1), c(225, 1), c(315, 1)], group: [[1, 0, 3, 2], [3, 2, 1, 0]], law: "x₂ = x₁³ and x₃ = −x₁" },
  { name: ["X", 4, " − X − 1"], places: [[1.22074, 0], [-0.24813, 1.03398], [-0.72449, 0], [-0.24813, -1.03398]], group: [[1, 2, 3, 0], [1, 0, 2, 3]], law: "" },
];

/** All products of the given permutations. */
export function generated(gens: Perm[], n: number): Perm[] {
  const all = [Array.from({ length: n }, (_, i) => i)];
  for (const p of all) for (const s of gens) {
    const q = p.map((i) => s[i]);
    if (!all.some((x) => x.join() === q.join())) all.push(q);
  }
  return all;
}

export function permutations(n: number): Perm[] {
  if (!n) return [[]];
  return permutations(n - 1).flatMap((p) => Array.from({ length: n }, (_, i) => [...p.slice(0, i), n - 1, ...p.slice(i)])).sort((a, b) => a.join().localeCompare(b.join()));
}

/** The islands; the first contains the numbering 0, 1, 2, … */
export function islands(gens: Perm[], n: number): Perm[][] {
  const g = generated(gens, n);
  const out: Perm[][] = [];
  for (const p of permutations(n)) if (!out.some((is) => is.some((q) => q.join() === p.join()))) out.push(g.map((s) => p.map((i) => s[i])));
  return out;
}

export const exchange = (p: Perm, a: number, b: number): Perm => p.map((r) => (r === a ? b : r === b ? a : r));
