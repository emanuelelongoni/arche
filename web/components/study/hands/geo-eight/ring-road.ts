// Cars of the length 1 on a ring road of the length 6, and the sum of all their overlaps, counted twice.
export const RING = 6;

/** The way between two places, the shorter way round. */
export const apart = (p: number, q: number) => {
  const d = Math.abs(p - q) % RING;
  return Math.min(d, RING - d);
};
/** How much two cars overlap whose middles are so far apart. */
export const tent = (d: number) => Math.max(0, 1 - Math.abs(d));

/** Pair by pair: every car with every car, itself included. */
export const byPairs = (at: number[]) => at.reduce((s, p) => s + at.reduce((t, q) => t + tent(apart(p, q)), 0), 0);

/** How many cars the sum counts for each wave: the share of the wave that turns `k` times on the ring, both ways round together. */
export function share(at: number[], k: number): number {
  const a = (2 * Math.PI * k) / RING;
  const [x, y] = [Math.cos, Math.sin].map((f) => at.reduce((s, p) => s + f(a * p), 0));
  const u = a / 2;
  const strength = k === 0 ? 1 : (Math.sin(u) / u) ** 2;
  return ((k === 0 ? 1 : 2) * strength * (x * x + y * y)) / RING;
}

export const evenly = (n: number) => Array.from({ length: n }, (_, i) => (i * RING) / n);
