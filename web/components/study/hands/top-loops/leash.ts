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

/** The sum of the short signed angles from each point of a closed list to the next, seen from 0, in full turns; null if one of the points is closer to 0 than 1e-6. If no straight piece between two neighbours passes through 0, this is how often the polygon turns around 0. */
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

/** An estimate from above of the least distance from 0 to the image of the circle with radius r. Around each of the N points that is no farther from 0 than its two neighbours a search goes on between these neighbours, and the least value found counts. */
export function nearest(m: number, r: number): number {
  const far = (k: number) => Math.hypot(...MAPS[m].at(cis(k / N).map((c) => r * c) as C));
  const all = Array.from({ length: N }, (_, k) => far(k));
  let least = Math.min(...all);
  // If all values are equal up to rounding, as on small circles or for a constant, there is nothing to search for.
  if (Math.max(...all) - least < 1e-12) return least;
  for (let k = 0; k < N; k++) {
    if (all[k] > all[(k + 1) % N] || all[k] > all[(k + N - 1) % N]) continue;
    let [a, b] = [k - 1, k + 1];
    for (let i = 0; i < 60; i++) {
      const [p, q] = [a + (b - a) / 3, b - (b - a) / 3];
      if (far(p) < far(q)) b = q;
      else a = p;
    }
    least = Math.min(least, far((a + b) / 2));
  }
  return least;
}
