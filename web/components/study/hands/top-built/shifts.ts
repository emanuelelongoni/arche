// Orbits of the line under the shifts by the multiples of 1/n. Places are whole numbers of parts of a unit, so that nothing is rounded.

export const UNIT = 27720 * 2;
/** How far the orbits of two places are apart, for the shifts by multiples of 1/n: 0 if they are one orbit. */
export function apart(x: number, y: number, n: number) {
  const step = UNIT / n;
  const d = (((x - y) % step) + step) % step;
  return Math.min(d, step - d);
}
/** The points of an orbit from `lo` to `hi`. */
export function orbit(x: number, n: number, lo: number, hi: number) {
  const step = UNIT / n;
  const out = [];
  for (let k = Math.ceil((lo - x) / step); x + k * step <= hi; k++) out.push(x + k * step);
  return out;
}
