/* Pairs of roots of two polynomials, sorted by the rational equations that they satisfy.
   All roots lie in the field of t and z, where t is the positive number with t^12 = 2 and z = cos 15° + i sin 15°.
   A root is t^k · √3^e · z^j. An automorphism sends t to z^(2a) t and z to z^b with b odd and not divisible by 3.
   Since t^6 = √2 = z^3 + z^-3, the parity of a is given by b. So there are at most 48 automorphisms. The field has degree 48 and is a
   splitting field, so there are 48, and every such pair (a, b) occurs (claim m9 in mathematics.yaml of the reading gives the reasons). */
export type Root = { k: number; e: 0 | 1; j: number };

const mod = (n: number, m: number) => ((n % m) + m) % m;
const UNITS = [1, 5, 7, 11, 13, 17, 19, 23];
/** Whether z ↦ z^b keeps √2, and whether it keeps √3. */
const keepsTwo = (b: number) => Math.cos((45 * b * Math.PI) / 180) > 0;
const keepsThree = (b: number) => Math.cos((30 * b * Math.PI) / 180) > 0;
export const GROUP = UNITS.flatMap((b) => [0, 1, 2, 3, 4, 5].map((h) => ({ a: 2 * h + (keepsTwo(b) ? 0 : 1), b })));

export const move = ({ a, b }: { a: number; b: number }, r: Root): Root => ({ ...r, j: mod(b * r.j + 2 * a * r.k + (r.e && !keepsThree(b) ? 12 : 0), 24) });

/** The n roots of absolute value 2^(k/12) √3^e, the first at 15·from degrees. */
const ring = (n: number, k: number, e: 0 | 1, from = 0): Root[] => Array.from({ length: n }, (_, i) => ({ k, e, j: from + (24 / n) * i }));
export const POLYNOMIALS: { x: [number, string]; roots: Root[] }[] = [
  { x: [2, " − 2"], roots: ring(2, 6, 0) },
  { x: [2, " + 3"], roots: ring(2, 0, 1, 6) },
  { x: [3, " − 2"], roots: ring(3, 4, 0) },
  { x: [3, " − 4"], roots: ring(3, 8, 0) },
  { x: [4, " + 1"], roots: ring(4, 0, 0, 3) },
  { x: [4, " − 2"], roots: ring(4, 3, 0) },
  { x: [4, " + 2"], roots: ring(4, 3, 0, 3) },
  { x: [6, " − 2"], roots: ring(6, 2, 0) },
  { x: [6, " + 108"], roots: ring(6, 4, 1, 2) },
];

/** colour[r][c] for the pair of the r-th root of f and the c-th root of g: equal numbers if some automorphism carries one pair to the other. */
export function colours(f: Root[], g: Root[]): number[][] {
  const out = f.map(() => g.map(() => -1));
  let next = 0;
  for (let r = 0; r < f.length; r++)
    for (let c = 0; c < g.length; c++) {
      if (out[r][c] >= 0) continue;
      for (const s of GROUP) out[f.findIndex((x) => x.j === move(s, f[r]).j)][g.findIndex((x) => x.j === move(s, g[c]).j)] = next;
      next++;
    }
  return out;
}

/** For each colour, how often it stands in a row, and how often in a column. */
export function pieces(table: number[][]) {
  const n = Math.max(...table.flat()) + 1;
  return Array.from({ length: n }, (_, i) => ({ row: table[0].filter((x) => x === i).length, column: table.filter((r) => r[0] === i).length }));
}
