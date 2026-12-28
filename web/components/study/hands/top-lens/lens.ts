import { gcd } from "../numbers.ts";

export const mod = (a: number, p: number) => ((a % p) + p) % p;
/** The numbers from 0 to p − 1 that have no common divisor with p. For p = 1 this is 0. */
export const units = (p: number) => Array.from({ length: p }, (_, q) => q).filter((q) => gcd(q, p) === 1);
export const inverse = (q: number, p: number) => units(p).find((r) => mod(q * r, p) === mod(1, p))!;

const sorted = (a: number[]) => [...new Set(a)].sort((x, y) => x - y);
/** The numbers for which the space is known to be the same as for q: ±q and ±1/q. */
export const same = (p: number, q: number) => sorted([q, -q, inverse(q, p), -inverse(q, p)].map((r) => mod(r, p)));
/** The numbers that the test with squares allows beside q: all ±k²q. */
export const allowed = (p: number, q: number) => sorted(units(p).flatMap((k) => [mod(k * k * q, p), mod(-k * k * q, p)]));
export const families = (p: number) => sorted(units(p).map((q) => same(p, q)[0])).map((q) => same(p, q));

/** The line (e^{iqθ}, e^{ipθ}) on the skin, cut open to a square: `round` to the right and `along` upwards, both from 0 to 1. */
export function strands(p: number, q: number): [number, number, number, number][] {
  const n = Math.max(1, gcd(p, q));
  const [P, Q] = [p / n, q / n];
  const cuts = sorted([0, 1, ...upTo(P), ...upTo(Q)]);
  return cuts.slice(1).map((t, i) => {
    const s = cuts[i];
    const m = (s + t) / 2;
    const [x, y] = [Math.floor(Q * m), Math.floor(P * m)];
    return [Q * s - x, P * s - y, Q * t - x, P * t - y];
  });
}
const upTo = (n: number) => Array.from({ length: Math.abs(n) }, (_, i) => i / Math.abs(n));

/** How often a closed way in the plane goes round 0. The way must miss 0, and its steps must be small. */
export function winding(points: [number, number][]) {
  let sum = 0;
  points.forEach(([x, y], i) => {
    const [u, v] = points[(i + 1) % points.length];
    sum += Math.atan2(x * v - y * u, x * u + y * v);
  });
  return Math.round(sum / (2 * Math.PI));
}
/** (1 − s)z + s z⁶ at the point z = r e^{2πit}. */
export function between(s: number, t: number, r = 1): [number, number] {
  const [a, b] = [2 * Math.PI * t, 12 * Math.PI * t];
  return [(1 - s) * r * Math.cos(a) + s * r ** 6 * Math.cos(b), (1 - s) * r * Math.sin(a) + s * r ** 6 * Math.sin(b)];
}
/** The distance from 0 of the five zeros that are not 0. */
export const fiveAt = (s: number) => ((1 - s) / s) ** 0.2;
