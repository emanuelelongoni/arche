// Numbers and small collections for the readings on counting.
import { factorial, upTo } from "../grp-permutations/perm.ts";

export const binom = (n: number, k: number): number => (k < 0 || k > n ? 0 : Math.round(upTo(k).reduce((p, i) => (p * (n - i)) / (i + 1), 1)));
export const total = (a: number[]) => a.reduce((x, y) => x + y, 0);
/** How many words can be written with these numbers of equal letters. */
export const words = (k: number[]) => factorial(total(k)) / k.reduce((p, x) => p * factorial(x), 1);

/** All words of length k with n letters, sorted into the selections that are left if the order is forgotten. */
export function selections(n: number, k: number, twice: boolean): string[][] {
  const all = upTo(k).reduce<string[]>((ws) => ws.flatMap((w) => [..."abcd".slice(0, n)].filter((x) => twice || !w.includes(x)).map((x) => w + x)), [""]);
  const by = new Map<string, string[]>();
  for (const w of all) {
    const s = [...w].sort().join("");
    by.set(s, [...(by.get(s) ?? []), w]);
  }
  return [...by.values()];
}

/** How often an element of d sets is counted in S₀ − S₁ + S₂ − … up to S_r. */
export const weight = (d: number, r: number) => total(upTo(r + 1).map((j) => (j % 2 ? -1 : 1) * binom(d, j)));

/** In the column of each position p of the table top: who has the right card, if card c lies at place at[c] and moves p steps on. */
export const fits = (at: number[]) => upTo(at.length).map((p) => upTo(at.length).filter((c) => (at[c] + p) % at.length === c));

/** The chance that nobody among n people gets their own hat, as the unfinished sum. */
export const nobody = (n: number) => total(upTo(n + 1).map((k) => (k % 2 ? -1 : 1) / factorial(k)));
export const wrong = (n: number) => Math.round(nobody(n) * factorial(n));
