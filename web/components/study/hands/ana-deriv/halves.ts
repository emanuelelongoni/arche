// The hunt: ten kilometres in four minutes, halved again and again. A span is a word of 0 (first half) and 1 (second half).
import { speed, way } from "./car.ts";

export const MINUTES = 4;
export const WHOLE = 150; // kilometres an hour, over the whole way
export const KINK = 4 / 3; // the minute at which the needle of the second car jumps
export const DEEPEST = 12;
const W = [0, 2.2, 4.4, 7.6, 10];

export interface Drive {
  name: string;
  /** Kilometres after t minutes. */
  way: (t: number) => number;
  /** The needle, if there is a speed at this moment. */
  needle: (t: number) => number | null;
}
export const DRIVES: Drive[] = [
  { name: "a needle that moves smoothly", way: (t) => way(W, t), needle: (t) => speed(W, t) * 60 },
  {
    name: "a needle that jumps from 120 to 165",
    way: (t) => (t <= KINK ? 2 * t : 2 * KINK + (t - KINK) * 2.75),
    needle: (t) => (t === KINK ? null : t < KINK ? 120 : 165),
  },
];

export const span = (path: number[]): [number, number] => {
  let [u, v] = [0, MINUTES];
  for (const half of path) {
    const m = (u + v) / 2;
    if (half) u = m;
    else v = m;
  }
  return [u, v];
};
/** Kilometres an hour from u to v. */
export const average = (d: Drive, u: number, v: number) => ((d.way(v) - d.way(u)) / (v - u)) * 60;
/** The averages of the whole and of each span on the way to this one. */
export const averages = (d: Drive, path: number[]) => Array.from({ length: path.length + 1 }, (_, n) => average(d, ...span(path.slice(0, n))));

const least = WHOLE - 1e-6;
/** What the page says about the last choice. */
export function verdict(i: number, path: number[]): string {
  const d = DRIVES[i];
  const all = averages(d, path);
  const [u, v] = span(path);
  const now = all.at(-1)!;
  if (!path.length) return "The dot shows where the car was in the middle of the time. Which half will you keep?";
  if (i === 1 && path.length > 1 && u < KINK && KINK < v) return "The needle jumps inside this span, at 12:01:20. As long as you keep this moment, the averages go to and fro between 135 and 150, and they never settle.";
  if (now < least) return all.at(-2)! < least ? "Still slower than 150. At an earlier step you left a half that was faster than 150." : `Slower than 150. So the other half was faster than 150. ${i === 1 && path.length === 1 ? "Go back and take that one, or stay with the jump, at 12:01:20, and see what the averages do." : "Go back and take that one."}`;
  if (i === 1 && path.length > 1) return "The needle does not move in this span. Each shorter span inside it has the same average.";
  const last = all.slice(-3);
  if (path.length > 5 && Math.max(...last) - Math.min(...last) < 2) return "The averages hardly change any more, and this piece of the graph looks straight.";
  return "At least 150. Halve it again.";
}
