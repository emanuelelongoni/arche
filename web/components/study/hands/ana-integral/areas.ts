// The sum f(1) + … + f(n) and the area under f from 1 to n, for f(x) = 1/xᵖ, and for a function that is a row of narrow peaks.
export const power = (p: number) => (x: number) => x ** -p;
/** The peak over k has the height 1 and stands on a base of the width 2⁻ᵏ. */
export const peaks = (x: number) => {
  const k = Math.max(1, Math.round(x));
  return Math.max(0, 1 - Math.abs(x - k) * 2 ** (k + 1));
};
export const areaOf = (p: number, n: number) => (Math.abs(p - 1) < 1e-9 ? Math.log(n) : (n ** (1 - p) - 1) / (1 - p));
/** Term by term up to 40, and from there on by the formula of Euler and Maclaurin. */
export function sumOf(p: number, n: number) {
  const f = power(p);
  const m = Math.min(n, 40);
  let s = 0;
  for (let k = m; k >= 1; k--) s += f(k);
  if (n === m) return s;
  const slope = (x: number) => -p * x ** (-p - 1);
  return s + areaOf(p, n) - areaOf(p, m) + (f(n) - f(m)) / 2 + (slope(n) - slope(m)) / 12;
}
/** Half of the first peak, half of the last, and all between them. */
export const peakArea = (n: number) => (n === 1 ? 0 : 1 / 8 + 2 ** -n / 4 + Array.from({ length: n - 2 }, (_, i) => 2 ** -(i + 2) / 2).reduce((a, b) => a + b, 0));

export interface Profile {
  name: string;
  of: (x: number) => number;
  /** Half the width that is drawn. */
  reach: number;
  area: string;
  volume: string;
}
export const PROFILES: Profile[] = [
  { name: "the bell", of: (x) => Math.exp(-x * x), reach: 2, area: "√π", volume: "π" },
  { name: "a tent", of: (x) => Math.max(0, 1 - Math.abs(x)), reach: 1.1, area: "1", volume: "1" },
  { name: "a parabola", of: (x) => Math.max(0, 1 - x * x), reach: 1.1, area: "4⁄3", volume: "16⁄9" },
  { name: "a box", of: (x) => (Math.abs(x) <= 1 ? 1 : 0), reach: 1.4, area: "2", volume: "4" },
];
export const hill = (p: Profile, x: number, y: number) => p.of(x) * p.of(y);
/** How far from the centre, in this direction, the hill is still at least as high as c. */
export function edgeOf(p: Profile, c: number, angle: number) {
  let [lo, hi] = [0, 6];
  for (let i = 0; i < 40; i++) {
    const m = (lo + hi) / 2;
    if (hill(p, m * Math.cos(angle), m * Math.sin(angle)) >= c) lo = m;
    else hi = m;
  }
  return lo;
}
/** The least and the greatest height on the circle of radius r. */
export function onCircle(p: Profile, r: number): [number, number] {
  const all = Array.from({ length: 361 }, (_, i) => hill(p, r * Math.cos((i * Math.PI) / 180), r * Math.sin((i * Math.PI) / 180)));
  return [Math.min(...all), Math.max(...all)];
}
