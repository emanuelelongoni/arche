import { STEPS, mod7, places, town, type Place } from "../top-simplicial/net.ts";

/** A table without disagreement on the tyre with seven towns: x times the first column of the diary, y times the second, and the differences of seven clocks. */
export type Table = { x: number; y: number; clocks: readonly number[] };

/** The number on the road that leaves town i with step s (0 to 5, as in STEPS). */
export const onRoad = ({ x, y, clocks }: Table, i: number, s: number) => {
  const [a, b] = STEPS[s];
  return x * a + y * b + clocks[mod7(i + a + 2 * b)] - clocks[i];
};

/** The numbers that a trip meets, one for each step. */
export function met(t: Table, start: number, steps: readonly number[]) {
  const at = places(steps).map((p) => town(start, p));
  return steps.map((s, i) => onRoad(t, at[i], s));
}
export const sum = (all: readonly number[]) => all.reduce((s, n) => s + n, 0);
export const stepsOf = (steps: readonly number[]): Place => places(steps).at(-1)!;
/** On how many of the 21 roads the clocks have changed the number. */
export const changed = ({ clocks }: Table) => sum(clocks.map((c, i) => [1, 2, 3].filter((s) => clocks[mod7(i + s)] !== c).length));

/** The product of two tables on each of the fourteen fields: f on the front road times g on the back road. Fields as in net.ts, 0 to 6 for {i, i+1, i+3} and 7 to 13 for {i, i+2, i+3}. */
export const product = (f: Table, g: Table) => Array.from({ length: 14 }, (_, n) => (n < 7 ? onRoad(f, n, 0) * onRoad(g, mod7(n + 1), 1) : onRoad(f, n - 7, 1) * onRoad(g, mod7(n - 5), 0)));
/** The sum over the tyre, where the second kind of fields counts with a minus. */
export const total = (values: readonly number[]) => sum(values.map((v, n) => (n < 7 ? v : -v)));
