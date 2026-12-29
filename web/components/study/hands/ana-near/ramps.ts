// Evenings with a dimmer. A ramp is dark until `s`, bright from `t` on, and grows evenly between. Times are minutes after eight.

export interface Ramp {
  s: number;
  t: number;
}
export const light = ({ s, t }: Ramp, x: number) => (x <= s && s < t ? 0 : x >= t ? 1 : x <= s ? 0 : (x - s) / (t - s));
/** The nth evening of the text. */
export const evening = (n: number): Ramp => ({ s: 0, t: 60 / (n + 1) });
export const SWITCH: Ramp = { s: 0, t: 0 };

/** The area between two ramps, in hours. Between neighbouring corners the difference is linear, and the gap is its absolute value. If the difference
 * changes its sign, the piece is split there. */
export function area(f: Ramp, g: Ramp): number {
  const at = [f.s, f.t, g.s, g.t].sort((x, y) => x - y);
  let sum = 0;
  for (let i = 0; i < 3; i++) {
    const w = at[i + 1] - at[i];
    if (!w) continue;
    // The values just inside the piece, so that a jump at its end does not count.
    const inner = (r: Ramp, end: 0 | 1) => {
      const [m, d] = [(at[i] + at[i + 1]) / 2, w / 4];
      const [l, h] = [light(r, m - d), light(r, m + d)];
      return end ? h + (h - l) / 2 : l - (h - l) / 2;
    };
    const [p, q] = [inner(f, 0) - inner(g, 0), inner(f, 1) - inner(g, 1)];
    sum += p * q >= 0 ? (w * Math.abs(p + q)) / 2 : (w * (p * p + q * q)) / (2 * Math.abs(p - q));
  }
  return sum / 60;
}
export interface Peak {
  /** The least upper bound of the gaps. */
  v: number;
  /** The moment where the gap is `v`, or just before which it comes as close to `v` as one likes. */
  at: number;
  /** The two heights at `at`, or their limits from the left if `v` is not reached. */
  heights: [number, number];
  reached: boolean;
}
/** The height just before the moment `x`. Only a switch jumps, and it is bright at the moment of the jump. */
const before = (r: Ramp, x: number) => (r.s === r.t && x === r.t ? 0 : light(r, x));
/**
 * Where two ramps are farthest apart. Between neighbouring corners the gap is the absolute value of a linear function, so its least
 * upper bound is the value at a corner or the limit from the left there. The second need not be reached.
 */
export function peak(f: Ramp, g: Ramp): Peak {
  let best: Peak = { v: -1, at: 0, heights: [0, 0], reached: true };
  for (const at of [f.s, f.t, g.s, g.t])
    for (const [height, reached] of [[light, true], [before, false]] as const) {
      const heights: [number, number] = [height(f, at), height(g, at)];
      const v = Math.abs(heights[0] - heights[1]);
      if (v > best.v || (v === best.v && reached && !best.reached)) best = { v, at, heights, reached };
    }
  return best;
}
/** The largest gap, or the least upper bound of the gaps if none is the largest. */
export const gap = (f: Ramp, g: Ramp) => peak(f, g).v;
/**
 * What the area and the largest gap tend to, from a ramp to later and later evenings. For s < t this is the claim m11 of the reading.
 * For a switch at the moment a: the area from the evening n to SWITCH is a triangle, 1/(2(n+1)) hours, and this goes to 0. By the
 * triangle inequality the areas to any curve tend to its area to SWITCH, and for the switch at a this is |a| minutes. If a <= 0, the switch is
 * bright at a and every evening is dark there, so the gap is 1. If a > 0, the late evenings are bright before a and the switch is not
 * yet, so the gap is 1 again.
 */
export const lastArea = (f: Ramp) => area(f, SWITCH);
export const lastGap = (f: Ramp) => (f.s === f.t ? 1 : Math.max(light(f, 0), 1 - light(f, 0)));
