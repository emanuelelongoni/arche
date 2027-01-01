// A stick from which the middle is cut again and again: one quarter, 1/16, ... or always a third.
import { about } from "../numbers.ts";

export interface Dust {
  name: string;
  /** The length of a stick after n steps. */
  stick: (n: number) => number;
  /** The length of each piece cut out in step n. */
  cut: (n: number) => number;
  /** The length of the dust in the whole stick. */
  total: number;
}
export const DUSTS: Dust[] = [
  { name: "cuts of ¼, 1/16, 1/64, …", stick: (n) => (2 ** -n + 4 ** -n) / 2, cut: (n) => 4 ** -n, total: 0.5 },
  { name: "always a third", stick: (n) => 3 ** -n, cut: (n) => 3 ** -n, total: 0 },
];
/** The part of a stick after n steps that is dust. */
export const part = (d: Dust, n: number) => d.total / 2 ** n / d.stick(n);
/** The sticks that k more steps leave of a stick after n steps, as parts of it. */
export function left(d: Dust, n: number, k: number): [number, number][] {
  let all: [number, number][] = [[0, d.stick(n)]];
  for (let i = 1; i <= k; i++) all = all.flatMap(([a, b]) => [[a, a + d.stick(n + i)], [b - d.stick(n + i), b]] as [number, number][]);
  return all.map(([a, b]) => [a / d.stick(n), b / d.stick(n)]);
}

/** The same numbers exactly, as fractions in lowest terms: a stick after n steps, and the parts of it that the next cut and the dust take. */
export const exactly = (d: Dust, n: number): Record<"stick" | "cut" | "dust", [number, number]> =>
  d.total
    ? { stick: [2 ** n + 1, 2 ** (2 * n + 1)].map((v) => (n ? v : v / 2)) as [number, number], cut: [1, 2 * (2 ** n + 1)], dust: [2 ** n, 2 ** n + 1] }
    : { stick: [1, 3 ** n], cut: [1, 3], dust: [0, 1] };
const written = ([p, q]: [number, number]) => (q === 1 ? `${p}` : `${p}/${q}`);
const percent = ([p, q]: [number, number], places: number) => `that is ${about((100 * p) / q, places)} per cent`;
/** What the page writes about a stick after n steps. The fractions are exact, and a rounded number is called "about". */
export function readout(d: Dust, n: number) {
  const { stick, cut, dust } = exactly(d, n);
  const long = stick[0] / stick[1];
  return {
    stick: written(stick) + (n ? `, that is ${about(long, Math.max(4, 2 - Math.floor(Math.log10(long))))}` : ""),
    cut: `${written(cut)} of it, ${percent(cut, cut[1] > 100 ? 2 : 1)}`,
    dust: d.total ? `${written(dust)} of this stick is dust, ${percent(dust, dust[1] > 100 ? 2 : 1)}.` : "No part of its length is dust.",
  };
}
