/* Subgroups of Z/8 × Z/4 × Z/2, and whether an automorphism carries one to another. An element is a number from 0 to 63. */
import { columns, type Shape } from "./types.ts";

export type Triple = [number, number, number];
export const MODULI: Triple = [8, 4, 2];
export const code = ([a, b, c]: Triple) => (a & 7) * 8 + (b & 3) * 2 + (c & 1);
export const triple = (g: number): Triple => [g >> 3, (g >> 1) & 3, g & 1];
const ALL = Array.from({ length: 64 }, (_, g) => g);
const SUM = ALL.map((g) => ALL.map((h) => code(triple(g).map((v, i) => v + triple(h)[i]) as Triple)));
export const sum = (g: number, h: number) => SUM[g][h];
export const times = (k: number, g: number) => code(triple(g).map((v) => v * k) as Triple);
export const DOUBLES = new Set(ALL.map((g) => times(2, g)));

export function generated(gens: number[]) {
  const out = new Set([0]);
  for (const g of gens) for (const h of [...out]) for (let k = 1, x = sum(h, g); k < 8; k++, x = sum(x, g)) out.add(x);
  return out;
}
/** Rows from the numbers of solutions of 2x = 0, 4x = 0 and 8x = 0. The heights of the columns are the rows of the turned diagram. */
const rows = (counts: number[]): Shape => columns(counts.map((n, i) => Math.log2(n / (i ? counts[i - 1] : 1))).filter(Boolean));
export const type = (h: Set<number>) => rows([2, 4, 8].map((n) => [...h].filter((x) => times(n, x) === 0).length));
export const quotient = (h: Set<number>) => rows([2, 4, 8].map((n) => ALL.filter((x) => h.has(times(n, x))).length / h.size));

/** The images of the three unit vectors under an automorphism that carries the subgroup of `gens` onto k, or null. */
export function carry(gens: number[], h: Set<number>, k: Set<number>): Triple | null {
  if (h.size !== k.size) return null;
  const kill = (n: number) => ALL.filter((x) => times(n, x) === 0);
  const [B, C] = [kill(4), kill(2)];
  const parts = gens.map(triple);
  for (const a of ALL)
    for (const b of B)
      for (const c of C) {
        const f = ([u, v, w]: Triple) => sum(sum(times(u, a), times(v, b)), times(w, c));
        if (!parts.every((g) => k.has(f(g)))) continue;
        // It is injective if none of the seven elements of order two goes to 0.
        if ([1, 4, 5, 32, 33, 36, 37].every((x) => f(triple(x)) !== 0)) return [a, b, c];
      }
  return null;
}
