// The wheel of a film, and real maps of the plane as exponentials.
import { add, det, times, trace, type Four } from "../ana-plane/two.ts";

/** What the eye sees of a turn by `turn` degrees, if a wheel has so many spokes: the shortest way, forward if both are equally short. */
export function looks(turn: number, spokes: number) {
  const gap = 360 / spokes;
  const rest = ((turn % gap) + gap) % gap;
  return rest > gap / 2 + 1e-9 ? rest - gap : rest;
}

export type Law = { B: Four; many: boolean } | { why: "flat" | "over" | "factors" | "line" };
const J: Four = [0, -1, 1, 0];
/** A real B with e^B = M, with k more full turns where that is possible, or the reason why there is none. */
export function law(M: Four, k = 0): Law {
  const [d, h] = [det(M), trace(M) / 2];
  if (Math.abs(d) < 1e-9) return { why: "flat" };
  if (d < 0) return { why: "over" };
  const q = h * h - d;
  const N = add(M, [-h, 0, 0, -h]);
  const one = (x: number): Four => [x, 0, 0, x];
  if (q < -1e-9) {
    const w = Math.sqrt(-q);
    return { B: add(one(Math.log(d) / 2), times((Math.atan2(w, h) + 2 * Math.PI * k) / w, N)), many: true };
  }
  if (q > 1e-9) {
    if (h < 0) return { why: "factors" };
    const w = Math.sqrt(q);
    const [l, m] = [Math.log(h + w), Math.log(h - w)];
    return { B: add(one((l + m) / 2), times((l - m) / (2 * w), N)), many: false };
  }
  const scalar = N.every((x) => Math.abs(x) < 1e-9);
  if (scalar) return { B: add(one(Math.log(Math.abs(h))), times(Math.PI * (h > 0 ? 2 * k : 2 * k + 1), J)), many: true };
  return h > 0 ? { B: add(one(Math.log(h)), times(1 / h, N)), many: false } : { why: "line" };
}
