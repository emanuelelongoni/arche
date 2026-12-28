// A stick from which the middle is cut again and again: one quarter, 1/16, ... or always a third.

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
