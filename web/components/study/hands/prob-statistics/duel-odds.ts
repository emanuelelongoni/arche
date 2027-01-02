import { binomial } from "../prob-evidence/tests.ts";

/** The number ρ for two coins, with the chances p and q of heads. */
export const rho = (p: number, q: number) => Math.min(1, Math.sqrt(p * q) + Math.sqrt((1 - p) * (1 - q)));

/** For each number of heads in n tosses of the true coin its chance, and whether the wrong law explains it at least as well. */
export const heads = (n: number, p: number, q: number) =>
  Array.from({ length: n + 1 }, (_, k) => ({ k, chance: binomial(n, k, p), wrong: k * Math.log(q / p) + (n - k) * Math.log((1 - q) / (1 - p)) >= -1e-9 }));
export const wrongWins = (n: number, p: number, q: number) => heads(n, p, q).reduce((s, h) => (h.wrong ? s + h.chance : s), 0);
