// By how much a car is ahead of one that drives steadily from camera to camera.
import { AVERAGE, way, type Way } from "./car.ts";

/** The reader may pull the lead so far to each side, in kilometres. */
export const REACH = 1;
export const TS = Array.from({ length: 161 }, (_, i) => i / 40);
export const lead = (w: Way, t: number) => way(w, t) - AVERAGE * t;
/** How far the car gets ahead and behind, as the page says it. */
export function most(w: Way): string {
  const all = Array.from({ length: 4001 }, (_, i) => lead(w, i / 1000));
  const [up, down] = [Math.max(...all), -Math.min(...all)];
  const km = (v: number) => (v < 0.005 ? "less than 0.01 kilometres" : `about ${v.toFixed(2)} kilometres`);
  if (up < 1e-9) return `You are never ahead. At most you are ${km(down)} behind.`;
  if (down < 1e-9) return `You are never behind. At most you are ${km(up)} ahead.`;
  return `At most you are ${km(up)} ahead, and ${km(down)} behind.`;
}
