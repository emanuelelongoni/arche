// Chords of a graph from a to b: first from the left end, then to the right end.

import { f as wave, slope as steep } from "./trembling.ts";

export interface Road {
  name: string;
  f: (x: number) => number;
  slope: (x: number) => number;
  a: number;
  b: number;
}
export const ROADS: Road[] = [
  { name: "a calm road", f: (x) => x ** 3 / 3 - x, slope: (x) => x * x - 1, a: -0.5, b: 2 },
  { name: "a road that trembles at its start", f: wave, slope: steep, a: 0, b: 0.32 },
];
/** The ends of the chord at the moment m. For m = 0 and m = 2 both ends are the same, and the chord is a tangent. */
export const ends = ({ a, b }: Road, m: number): [number, number] => (m <= 1 ? [a, a + m * (b - a)] : [a + (m - 1) * (b - a), b]);
export function chord(r: Road, m: number): number {
  const [x, y] = ends(r, m);
  return x === y ? r.slope(x) : (r.f(y) - r.f(x)) / (y - x);
}
const cut = (g: (t: number) => number, lo: number, hi: number) => {
  const up = g(hi) > 0;
  for (let i = 0; i < 60; i++) {
    const m = (lo + hi) / 2;
    if (g(m) > 0 === up) hi = m;
    else lo = m;
  }
  return (lo + hi) / 2;
};
const N = 4000;
/** The first moment at which the chord has the slope c. */
export function moment(r: Road, c: number): number {
  const g = (m: number) => chord(r, m) - c;
  for (let i = 0; i < N; i++) {
    const [p, q] = [(2 * i) / N, (2 * (i + 1)) / N];
    if (g(p) === 0) return p;
    if (g(p) * g(q) <= 0) return cut(g, p, q);
  }
  return NaN;
}
/** A place between the ends of a chord at which the slope is that of the chord: where the graph is farthest from it. */
export function place(r: Road, m: number): number {
  const [x, y] = ends(r, m);
  if (x === y) return x;
  const c = chord(r, m);
  const off = (t: number) => Math.abs(r.f(t) - r.f(x) - c * (t - x));
  let [best, at] = [-1, 1];
  for (let i = 1; i < N; i++) if (off(x + ((y - x) * i) / N) > best) [best, at] = [off(x + ((y - x) * i) / N), i];
  let [lo, hi] = [x + ((y - x) * (at - 1)) / N, x + ((y - x) * (at + 1)) / N];
  for (let i = 0; i < 80; i++) {
    const [p, q] = [lo + (hi - lo) / 3, hi - (hi - lo) / 3];
    if (off(p) < off(q)) lo = p;
    else hi = q;
  }
  return (lo + hi) / 2;
}
