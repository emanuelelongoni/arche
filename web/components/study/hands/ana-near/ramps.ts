// Evenings with a dimmer. A ramp is dark until `s`, bright from `t` on, and grows evenly between. Times are minutes after eight.

export interface Ramp {
  s: number;
  t: number;
}
export const light = ({ s, t }: Ramp, x: number) => (x <= s && s < t ? 0 : x >= t ? 1 : x <= s ? 0 : (x - s) / (t - s));
/** The nth evening of the text. */
export const evening = (n: number): Ramp => ({ s: 0, t: 60 / (n + 1) });
export const SWITCH: Ramp = { s: 0, t: 0 };

/** The area between two ramps, in hours. Between neighbouring corners the gap is a straight line, which may cross 0. */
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
/** The largest gap (the least upper bound, if there is a jump). */
export function gap(f: Ramp, g: Ramp): number {
  const e = 1e-7;
  return Math.max(...[f.s, f.t, g.s, g.t].flatMap((x) => [x - e, x, x + e].map((y) => Math.abs(light(f, y) - light(g, y)))));
}
/** What the area and the largest gap tend to, from a ramp to later and later evenings. */
export const lastArea = (f: Ramp) => area(f, SWITCH);
export const lastGap = (f: Ramp) => (f.s === f.t ? 1 : Math.max(light(f, 0), 1 - light(f, 0)));
