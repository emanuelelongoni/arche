/** Voyages round a lighthouse: the angle after the time s, in full turns, and the distance. */
export const VOYAGES: { name: string; angle: (s: number) => number; far: (s: number) => number }[] = [
  { name: "once around", angle: (s) => s + 0.06 * Math.sin(4 * Math.PI * s), far: (s) => 1 + 0.2 * Math.sin(2 * Math.PI * s) },
  { name: "twice, the other way", angle: (s) => -2 * s, far: (s) => 1 - 0.3 * Math.sin(2 * Math.PI * s) },
  { name: "there and back", angle: (s) => 0.8 * Math.sin(Math.PI * s) ** 2, far: (s) => 1 + 0.25 * Math.sin(2 * Math.PI * s) },
  { name: "with a hurried round", angle: (s) => s + Math.min(1, 12 * s), far: (s) => 1 - 0.3 * Math.sin(Math.PI * Math.min(1, 12 * s)) ** 2 },
];

/** Into how many equal intervals the time is cut. With both ends there is one note more. */
export const NOTES = [3, 4, 6, 12, 24, 48];

/** The short angle from one direction to another, between −1/2 and 1/2; null if they are opposite. For the voyages and notes above: angles that are within 1e-9 of half a turn apart count as opposite. */
export function short(from: number, to: number): number | null {
  const d = to - from - Math.round(to - from);
  return Math.abs(Math.abs(d) - 0.5) < 1e-9 ? null : d;
}

/** The first angle, and the sums of the short angles after each of n intervals; null from the first pair on that counts as opposite. */
export function sums(v: number, n: number): (number | null)[] {
  const out: (number | null)[] = [VOYAGES[v].angle(0)];
  for (let k = 1; k <= n; k++) {
    const d = short(VOYAGES[v].angle((k - 1) / n), VOYAGES[v].angle(k / n));
    const last = out[k - 1];
    out.push(last === null || d === null ? null : last + d);
  }
  return out;
}
