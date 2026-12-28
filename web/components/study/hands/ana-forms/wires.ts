// The integral of the field of straight wires along a closed line on a picture, where down is plus. One unit of current gives 1 for each turn against the clock.
import type { Point } from "../top-singular/turns.ts";

/** The angle under which one sees the step from p to q from the wire, in full turns, against the clock. */
export const angle = ([px, py]: Point, [qx, qy]: Point, [wx, wy]: Point) => {
  const [a, b, c, d] = [px - wx, wy - py, qx - wx, wy - qy];
  return Math.atan2(a * d - b * c, a * c + b * d) / (2 * Math.PI);
};
/** What has been added up after each piece of the closed line, beginning with 0. */
export function running(line: readonly Point[], wires: readonly { at: Point; current: number }[]) {
  let s = 0;
  return [0, ...line.map((p, i) => (s += wires.reduce((t, w) => t + w.current * angle(p, line[(i + 1) % line.length], w.at), 0)))];
}
