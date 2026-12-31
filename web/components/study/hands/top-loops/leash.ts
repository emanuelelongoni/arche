export type C = [number, number];
export const mul = ([a, b]: C, [c, d]: C): C => [a * c - b * d, a * d + b * c];
export const cis = (t: number): C => [Math.cos(2 * Math.PI * t), Math.sin(2 * Math.PI * t)];

/** Two continuous functions of a complex number. */
export const MAPS: { name: string; at: (z: C) => C }[] = [
  {
    name: "z⁵ + z + 1",
    at: (z) => {
      const z2 = mul(z, z);
      const w = mul(mul(z2, z2), z);
      return [w[0] + z[0] + 1, w[1] + z[1]];
    },
  },
  {
    name: "z̄² + z",
    at: ([x, y]) => [x * x - y * y + x, -2 * x * y + y],
  },
];

export const N = 3600;
/** The image of the circle with radius r, as a closed list of points. */
export const image = (m: number, r: number): C[] => Array.from({ length: N }, (_, k) => MAPS[m].at(cis(k / N).map((c) => r * c) as C));

/** How often a closed list of points turns around 0; null if it passes through 0. */
export function turns(p: C[]): number | null {
  let sum = 0;
  for (let k = 0; k < p.length; k++) {
    const [a, b] = p[k];
    const [c, d] = p[(k + 1) % p.length];
    if (a * a + b * b < 1e-12) return null;
    sum += Math.atan2(a * d - b * c, a * c + b * d);
  }
  return Math.round(sum / (2 * Math.PI)) || 0;
}

/** The least distance from 0 to the image of the circle with radius r: the nearest of the points, and then a search between its two neighbours. */
export function nearest(m: number, r: number): number {
  const far = (k: number) => Math.hypot(...MAPS[m].at(cis(k / N).map((c) => r * c) as C));
  let best = 0;
  for (let k = 1; k < N; k++) if (far(k) < far(best)) best = k;
  let [a, b] = [best - 1, best + 1];
  for (let i = 0; i < 60; i++) {
    const [p, q] = [a + (b - a) / 3, b - (b - a) / 3];
    if (far(p) < far(q)) b = q;
    else a = p;
  }
  return Math.min(far(best), far((a + b) / 2));
}
