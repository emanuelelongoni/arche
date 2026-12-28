import { STEPS, mod7, onTyre, places, town, type Field, type Place } from "../top-simplicial/net.ts";

/** A river goes from field to field. From a field with its point up (kind 0) or down (kind 1) it can cross three roads. */
export type Crossing = { to: Field; road: Place; step: 0 | 1 | 2; toll: 1 | -1 };
/** The road is given by the place where it begins and its step, +1, +2 or +3. The toll is 1 if the river crosses it from right to left. */
export const ways = ([a, b, kind]: Field): Crossing[] =>
  kind
    ? [
        { to: [a, b, 0], road: [a, b], step: 2, toll: -1 },
        { to: [a - 1, b, 0], road: [a, b], step: 1, toll: 1 },
        { to: [a, b + 1, 0], road: [a, b + 1], step: 0, toll: 1 },
      ]
    : [
        { to: [a, b, 1], road: [a, b], step: 2, toll: 1 },
        { to: [a + 1, b, 1], road: [a + 1, b], step: 1, toll: -1 },
        { to: [a, b - 1, 1], road: [a, b], step: 0, toll: -1 },
      ];

/** The fields that a river passes, each step being one of the three ways of its field. */
export const course = (from: Field, steps: readonly number[]) => steps.reduce<Field[]>((all, s) => [...all, ways(all.at(-1)!)[s].to], [from]);

/** The tolls of a river on the 21 roads: tolls[town][step]. */
export function tolls(start: number, from: Field, steps: readonly number[]) {
  const all = Array.from({ length: 7 }, () => [0, 0, 0]);
  const at = course(from, steps);
  steps.forEach((s, i) => {
    const c = ways(at[i])[s];
    all[town(start, c.road)][c.step] += c.toll;
  });
  return all;
}

/** What a trip along the roads pays at each step. */
export const paid = (t: readonly (readonly number[])[], start: number, steps: readonly number[]) => {
  const at = places(steps).map((p) => town(start, p));
  return steps.map((s, i) => (s < 3 ? t[at[i]][s] : -t[at[i + 1]][s - 3]) || 0);
};

/** For a river that comes back to its field on the tyre: how far it went on the map. */
export const drift = (from: Field, steps: readonly number[]): Place => {
  const end = course(from, steps).at(-1)!;
  return [end[0] - from[0], end[1] - from[1]];
};
export const closed = (start: number, from: Field, steps: readonly number[]) => onTyre(start, course(from, steps).at(-1)!) === onTyre(start, from);

/** For tolls that come from heights of the lakes: these heights, the most frequent one being 0. Else null. */
export function heights(t: readonly (readonly number[])[]) {
  const h = Array<number | null>(7).fill(null);
  h[0] = 0;
  for (let n = 0; n < 7; n++)
    for (let i = 0; i < 7; i++)
      for (let s = 0; s < 3; s++) {
        const j = mod7(i + STEPS[s][0] + 2 * STEPS[s][1]);
        if (h[i] !== null && h[j] === null) h[j] = h[i]! + t[i][s];
        if (h[j] !== null && h[i] === null) h[i] = h[j]! - t[i][s];
      }
  const known = h as number[];
  const often = (x: number) => known.filter((y) => y === x).length;
  const usual = known.reduce((m, x) => (often(x) > often(m) ? x : m));
  const all = known.map((x) => x - usual);
  return all.every((x, i) => [0, 1, 2].every((s) => all[mod7(i + s + 1)] - x === t[i][s])) ? all : null;
}
