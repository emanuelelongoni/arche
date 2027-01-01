// The point 0 and the set K of all x with a < x ≤ 2, or a ≤ x ≤ 2 if a > 0. To each y in K belong V = (y/2, 3y/2) and U = (−y/2, y/2).

export const END = 2;
/** The parts of K that the chosen V do not cover, each with its two ends. */
export function left(a: number, chosen: number[]) {
  const out: [number, number][] = [];
  let at = a;
  /** Is the place `at` itself covered? Only 0 needs no cover. */
  let free = a === 0;
  for (const y of [...chosen].sort((p, q) => p - q)) {
    if (y / 2 > at || (y / 2 === at && !free)) out.push([at, y / 2]);
    if (1.5 * y > at) [at, free] = [1.5 * y, false];
    if (at > END) return out;
  }
  return [...out, [at, END] as [number, number]];
}
/** A next y that covers the upper end of what is left on the far right. */
export const next = (a: number, chosen: number[]) => left(a, chosen).at(-1)?.[1] ?? null;
