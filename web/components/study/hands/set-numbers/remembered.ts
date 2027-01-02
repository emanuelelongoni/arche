// The mathematics behind arrivals.tsx: what an instruction writes in a town, and the town in which each house remembers where one came from.
import { HOUSES, journey, upTo, type Town } from "./counting.ts";

export const INSTRUCTIONS = [
  { name: "1, 2, 4, 8, …", says: "Begin with 1, and always double.", first: 1, g: (y: number) => 2 * y },
  { name: "0, 1, 2, 0, 1, 2, …", says: "Begin with 0, always add 1, and write 0 in place of 3.", first: 0, g: (y: number) => (y + 1) % 3 },
  { name: "1, −1, 1, −1, …", says: "Begin with 1, and always change the sign.", first: 1, g: (y: number) => -y },
];

/** What is written at the houses, and the first house at which two different values are due, with the houses from which they come (-1: the beginning). */
export function told(t: Town, { first, g }: { first: number; g: (y: number) => number }) {
  const { way, back } = journey(t);
  const written = way.slice(1).reduce((o, _, i) => [...o, g(o[i])], [first]);
  const now = g(written.at(-1)!);
  const clash = back >= 0 && now !== written[back] ? { house: way[back], old: written[back], from: back ? way[back - 1] : -1, now, sender: way.at(-1)! } : null;
  return { way, back, written, clash };
}

/** One house of the town after some rememberings: its name in the old town, and the houses before it, the last one first. "nobody" ends the list at the beginning. */
export interface Home {
  house: number;
  from: (number | "nobody")[];
}
/** The houses that the walk sees after `times` rememberings, and the place to which the last sign leads back (-1 on a road without end, of which `show` houses are given). */
export function remembered(t: Town, times: number, show: number): { homes: Home[]; back: number } {
  const { way, back } = journey(t);
  const at = (k: number) => (k < way.length ? way[k] : back < 0 ? HOUSES + k - way.length : way[back + ((k - back) % (way.length - back))]);
  const homes = upTo(back < 0 ? show : way.length + times).map((k) => ({
    house: at(k),
    from: upTo(Math.min(times, k + 1)).map((i) => (i < k ? at(k - 1 - i) : "nobody" as const)),
  }));
  return { homes, back: back < 0 ? -1 : back + times };
}
