/** The copy is smaller by this factor, or by more on a very long sheet, and turned by this angle. */
const SCALE = 0.42;
export const TURN = -0.42;
/** The largest scale at which the turned copy lies wholly on a sheet of this size and can still be moved a little each way. */
export function scaleFor(W: number, H: number) {
  const c = Math.cos(TURN);
  const s = Math.abs(Math.sin(TURN));
  return Math.min(SCALE, (0.9 * (W - 8)) / (W * c + H * s), (0.9 * (H - 8)) / (W * s + H * c));
}
/** Is a point on the turned copy, if it lies this far to the right of the middle of the copy and below it? */
export function onCopy(right: number, down: number, W: number, H: number) {
  const c = Math.cos(TURN);
  const s = Math.sin(TURN);
  const scale = scaleFor(W, H);
  return Math.abs(right * c + down * s) <= (scale * W) / 2 && Math.abs(down * c - right * s) <= (scale * H) / 2;
}
