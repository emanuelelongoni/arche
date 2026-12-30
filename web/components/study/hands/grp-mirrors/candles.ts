import { gcd } from "../numbers.ts";
const turn = (t: number) => ((t % 360) + 360) % 360;

/** Images of a candle at t degrees under mirrors at 0 and at a degrees, round by round. */
export function images(a: number, t: number, rounds: number): number[][] {
  const seen = new Set([turn(t)]);
  const out = [[turn(t)]];
  for (let k = 0; k < rounds; k++) {
    const next: number[] = [];
    for (const x of out[out.length - 1]) for (const y of [turn(-x), turn(2 * a - x)]) if (!seen.has(y)) (seen.add(y), next.push(y));
    if (!next.length) break;
    out.push(next);
  }
  return out;
}
/** With whole degrees the turn by 2a comes back after so many steps. */
export const back = (a: number) => 360 / gcd(2 * a, 360);
/** The directions of all mirrors of the group, between 0 and 180 degrees. */
export const lines = (a: number) => Array.from({ length: back(a) }, (_, k) => (k * 180) / back(a));
