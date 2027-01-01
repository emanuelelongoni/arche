// The three travellers of the plane, and how large a ball of one fits into a ball of another.

export type Traveller = "crow" | "taxi" | "king";
export const far = (who: Traveller, x: number, y: number) => {
  const [a, b] = [Math.abs(x), Math.abs(y)];
  return who === "crow" ? Math.hypot(a, b) : who === "taxi" ? a + b : Math.max(a, b);
};
/**
 * The largest s such that the ball of `inner` with radius s around (x, y) lies in the ball of `outer` with radius r around (0, 0).
 * It is 0 or less if (x, y) does not lie in that ball.
 */
export function room(outer: Traveller, inner: Traveller, r: number, x: number, y: number) {
  const [a, b] = [Math.max(Math.abs(x), Math.abs(y)), Math.min(Math.abs(x), Math.abs(y))];
  const left = r - far(outer, x, y);
  if (outer === inner || left <= 0) return left;
  if (outer === "taxi") return inner === "crow" ? left / Math.SQRT2 : left / 2;
  if (outer === "king") return left;
  // In a disc the ball of the taxi touches first with the tip on the longer side, the king's with a corner.
  if (inner === "taxi") return Math.sqrt(r * r - b * b) - a;
  return (Math.sqrt(2 * r * r - (a - b) ** 2) - a - b) / 2;
}
/** The rim of a ball, as points of the plane. */
export const rim = (who: Traveller, s: number): [number, number][] =>
  who === "taxi"
    ? [[s, 0], [0, s], [-s, 0], [0, -s]]
    : who === "king"
      ? [[s, s], [-s, s], [-s, -s], [s, -s]]
      : Array.from({ length: 72 }, (_, i) => [s * Math.cos((i * Math.PI) / 36), s * Math.sin((i * Math.PI) / 36)]);
