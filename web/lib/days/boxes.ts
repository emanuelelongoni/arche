// A hundred boxes with a hundred numbers in them. box i holds the number inside[i]; counting begins at 0.
export function shuffled(n: number, random: () => number = Math.random): number[] {
  const inside = Array.from({ length: n }, (_, i) => i);
  for (let i = n - 1; i > 0; i--) {
    const j = Math.floor(random() * (i + 1));
    [inside[i], inside[j]] = [inside[j], inside[i]];
  }
  return inside;
}
/** The loops: from a box to the box whose number lies in it, until one is back. The longest comes first. */
export function loops(inside: number[]): number[][] {
  const seen = new Set<number>();
  const found: number[][] = [];
  for (let i = 0; i < inside.length; i++) {
    if (seen.has(i)) continue;
    const loop: number[] = [];
    for (let k = i; !seen.has(k); k = inside[k]) seen.add(k), loop.push(k);
    found.push(loop);
  }
  return found.sort((a, b) => b.length - a.length);
}
/** The chance that n people, n even, all find their number when each may open half of the boxes: no loop is longer than half. */
export const chance = (n: number) => 1 - Array.from({ length: n / 2 }, (_, k) => 1 / (n / 2 + 1 + k)).reduce((a, b) => a + b, 0);
/** The chance that exactly k of n people succeed when each opens half of the boxes at random. */
export function alone(n: number): number[] {
  let c = 0.5 ** n;
  return Array.from({ length: n + 1 }, (_, k) => ((c = k ? (c * (n - k + 1)) / k : c), c));
}
/** A random number maker that always gives the same numbers, for pictures that must not change. */
export function seeded(seed: number) {
  let a = seed;
  return () => {
    a = (a + 0x6d2b79f5) | 0;
    let t = Math.imul(a ^ (a >>> 15), 1 | a);
    t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
    return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
  };
}
