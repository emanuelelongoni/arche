// What is left when a volume of three vectors is multiplied out.

/** Three vectors by their coordinates: at[c][r] is the part of vector c at the basis vector r. */
export type Three = number[][];
export type Pick = [number, number, number];
export const PICKS: Pick[] = Array.from({ length: 27 }, (_, n) => [Math.floor(n / 9), Math.floor(n / 3) % 3, n % 3]);

/** The orders on the way to 1, 2, 3, each with one exchange more. Empty if a number stands there twice. */
export function way(p: Pick): Pick[] {
  if (new Set(p).size < 3) return [];
  const out: Pick[] = [p];
  for (let i = 0; i < 3; i++) {
    const now = [...out.at(-1)!] as Pick;
    if (now[i] === i) continue;
    const k = now.indexOf(i);
    [now[i], now[k]] = [now[k], now[i]];
    out.push(now);
  }
  return out;
}
/** 1 or -1 for the numbers 1, 2, 3 in some order, and 0 if one of them stands there twice. */
export const sign = (p: Pick) => (way(p).length ? (way(p).length % 2 ? 1 : -1) : 0);
export const factor = (m: Three, p: Pick) => p.reduce((f, r, c) => f * m[c][r], 1) || 0;
/** The number by which a term multiplies the volume of the basis. */
export const term = (m: Three, p: Pick) => factor(m, p) * sign(p) || 0;
export const total = (m: Three) => PICKS.reduce((s, p) => s + term(m, p), 0);
