import { ZEROS } from "./zeros.ts";

const TURN = 2 * Math.PI;

/** The height 2/|ρ| of the wave of the zero ρ = 1/2 + iγ. */
export const height = (g: number) => 2 / Math.hypot(0.5, g);

/** What the first n waves add to the drift at the time u: minus the sum of 2/|ρ| cos(γu − φ), where φ is the angle of ρ. */
export const lift = (n: number, u: number) => ZEROS.slice(0, n).reduce((s, g) => s - height(g) * Math.cos(g * u - Math.atan(2 * g)), 0);

/** How far a wave with the frequency g is from a whole number of turns at the time u, in turns, from −1/2 to 1/2. */
export const off = (g: number, u: number) => {
  const t = (g * u) / TURN;
  return t - Math.round(t);
};

/** The first stretch of time not before `from` in which the first k waves all are within `near` of a whole number of turns, or null if there is none up to `to`. Exact up to rounding: it runs through the intervals of the fastest wave and cuts them with those of the others. */
export function next(k: number, from: number, near = 0.1, to = 5000): [number, number] | null {
  const fast = ZEROS[k - 1];
  for (let n = Math.max(0, Math.floor((from * fast) / TURN) - 1); ((n - near) * TURN) / fast <= to; n++) {
    let parts: [number, number][] = [[Math.max(from, ((n - near) * TURN) / fast), ((n + near) * TURN) / fast]];
    for (let j = k - 2; j >= 0 && parts.length; j--) {
      const g = ZEROS[j];
      // An interval of the fastest wave is shorter than a turn of any slower one, so at most two of its intervals meet it.
      parts = parts.flatMap(([a, b]) => {
        const m = Math.floor((a * g) / TURN);
        return [m, m + 1]
          .map((q): [number, number] => [Math.max(a, ((q - near) * TURN) / g), Math.min(b, ((q + near) * TURN) / g)])
          .filter(([c, d]) => c <= d);
      });
    }
    parts = parts.filter(([a, b]) => a <= b).sort((p, q) => p[0] - q[0]);
    if (parts.length) return parts[0];
  }
  return null;
}
