/** Three friends write angles around a lamp. Places and angles are in degrees. */
export const SECTORS = [
  [-75, 75],
  [45, 195],
  [165, 315],
];

/** Directions around the lamp, each given by an angle along the way from -75 to 315, and how often it turns on a whole round. */
export const FIELDS = [
  { name: "as seen from the lamp", turns: 1, lift: (t: number) => t },
  { name: "turning twice", turns: 2, lift: (t: number) => 2 * t },
  { name: "forward and back", turns: 0, lift: (t: number) => 150 * Math.sin((t * Math.PI) / 180) },
  { name: "turning backwards", turns: -1, lift: (t: number) => -t },
];

/** What friend k writes at the place t of their sector, after adding n[k] turns. */
export const written = (which: number, n: number[], k: number, t: number) => FIELDS[which].lift(t) + 360 * n[k];

/** The differences c01, c12 and c02 in turns, where two of the friends have written. The third meets the first at 300, which is -60 for the first. */
export function differences(which: number, n: number[]) {
  const w = (k: number, t: number) => written(which, n, k, t) / 360;
  return [w(1, 60) - w(0, 60), w(2, 180) - w(1, 180), w(2, 300) - w(0, -60)].map((c) => Math.round(c) + 0);
}
