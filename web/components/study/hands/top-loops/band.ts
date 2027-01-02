export type P3 = [number, number, number];
/** A point of a band with so many half twists: a is the angle around the middle in turns, v from −1 to 1 goes across. */
export function band(twists: number, a: number, v: number): P3 {
  const t = 2 * Math.PI * a;
  const h = Math.PI * twists * a + 0.6;
  const r = 1 + 0.32 * v * Math.cos(h);
  return [r * Math.cos(t), r * Math.sin(t), 0.32 * v * Math.sin(h)];
}
/** After how many rounds one is back on the rim. */
export const rounds = (twists: number) => (twists % 2 ? 2 : 1);
/** The place on the rim after a rounds, without jumps. */
export const rim = (twists: number, a: number): P3 => band(twists, a, 1);
/** Seen from the front and from above: across, up, and how near. */
export const seen = ([x, y, z]: P3): P3 => [x, z * Math.cos(0.75) + y * Math.sin(0.75), z * Math.sin(0.75) - y * Math.cos(0.75)];
