// A track of straight pieces that goes upwards all the time, and the time of the way down without friction. Metres and seconds.
export const G = 9.81;
const N = 8;
/** The heights of the knots, up to 1 metre. They lie close together near the foot. */
export const HEIGHTS = Array.from({ length: N + 1 }, (_, i) => (i / N) ** 2);
/** The time from the height h. `across` holds how far each knot lies from the foot, sideways. */
export function time(across: number[], h: number): number {
  let sum = 0;
  for (let i = 0; i < N; i++) {
    const [low, high] = [HEIGHTS[i], HEIGHTS[i + 1]];
    if (h <= low) break;
    const longer = Math.hypot(across[i + 1] - across[i], high - low) / (high - low);
    sum += longer * 2 * (Math.sqrt(h - low) - Math.sqrt(Math.max(0, h - high)));
  }
  return sum / Math.sqrt(2 * G);
}
export const falls = (h: number) => Math.sqrt((2 * h) / G);
/** The cycloid with the height 1 at its top, through all knots: y = r (1 - cos φ), x = r (φ + sin φ) with r = 1/2. */
export const CYCLOID = HEIGHTS.map((y) => {
  const phi = Math.acos(1 - 2 * y);
  return (phi + Math.sin(phi)) / 2;
});
/** The place of a track at a height. */
export function place(across: number[], h: number): number {
  const i = Math.min(N - 1, Math.max(0, HEIGHTS.findLastIndex((y) => y <= h)));
  return across[i] + ((across[i + 1] - across[i]) * (h - HEIGHTS[i])) / (HEIGHTS[i + 1] - HEIGHTS[i]);
}
