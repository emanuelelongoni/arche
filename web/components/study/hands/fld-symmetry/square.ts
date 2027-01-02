// The roots c, ic, −c, −ic of X⁴ − 2 have the numbers 0 to 3. A permutation is the list of images.

export const isSymmetry = (p: number[]) => (p[2] - p[0] + 4) % 4 === 2 && (p[3] - p[1] + 4) % 4 === 2;
/** The swap that the reader makes: root i goes to the place `to`, and whoever was there goes back. */
export const exchange = (p: number[], i: number, to: number) => p.map((v, j) => (j === i ? to : v === to ? p[i] : v));

/** An automorphism of ℚ(c, i, √3): c goes to iᵃc, i to ei, √3 to t√3. */
export type Move = { a: number; e: 1 | -1; t: 1 | -1 };
export const MOVES: Move[] = [0, 1, 2, 3].flatMap((a) => ([1, -1] as const).flatMap((e) => ([1, -1] as const).map((t) => ({ a, e, t }))));
/** What one may put into the new base, and which automorphisms fix it. All real numbers contain c and √3, and conversely an automorphism that fixes c and √3 comes from one of ℂ that fixes ℝ. */
export const INTO: { name: string; fixed: (m: Move) => boolean }[] = [
  { name: "√2", fixed: ({ a }) => a % 2 === 0 },
  { name: "i", fixed: ({ e }) => e === 1 },
  { name: "c", fixed: ({ a }) => a === 0 },
  { name: "ic", fixed: ({ a, e }) => (a + (e < 0 ? 2 : 0)) % 4 === 0 },
  { name: "√3", fixed: ({ t }) => t === 1 },
  { name: "√6", fixed: ({ a, t }) => (a % 2 ? -1 : 1) * t === 1 },
  { name: "all real numbers", fixed: ({ a, t }) => a === 0 && t === 1 },
];
export const EIGHT = [1, -1].flatMap((e) => [0, 1, 2, 3].map((a) => ({ a, e: e as 1 | -1 })));
/** Where the root number k goes. */
export const goes = ({ a, e }: { a: number; e: number }, k: number) => (((a + e * k) % 4) + 4) % 4;
/** The symmetries of L = ℚ(c, i) that are left over a base with the chosen things in it. */
export const left = (chosen: boolean[]) => EIGHT.map(({ a, e }) => MOVES.some((m) => m.a === a && m.e === e && INTO.every((x, i) => !chosen[i] || x.fixed(m))));

const FIELDS: { name: string; fixed: (m: Move) => boolean }[] = [
  { name: "L itself", fixed: ({ a, e }) => a === 0 && e === 1 },
  { name: "ℚ(√2, i)", fixed: ({ a, e }) => a % 2 === 0 && e === 1 },
  { name: "ℚ(c)", fixed: INTO[2].fixed },
  { name: "ℚ(ic)", fixed: INTO[3].fixed },
  { name: "ℚ(√2)", fixed: INTO[0].fixed },
  { name: "ℚ(i)", fixed: INTO[1].fixed },
  { name: "ℚ(i√2)", fixed: ({ a, e }) => (a % 2 ? -1 : 1) * e === 1 },
  { name: "ℚ", fixed: () => true },
];
/** The field of all elements of L that the symmetries that are left fix. */
export const common = (on: boolean[]) => FIELDS.find((f) => EIGHT.every((m, i) => f.fixed({ ...m, t: 1 }) === on[i]))?.name;
