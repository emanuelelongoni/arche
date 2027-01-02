export const PLACES = 10;
export const WEIGHTS: { name: string; at: (n: number) => number; rest: number }[] = [
  { name: "½, ¼, ⅛, …", at: (n) => 2 ** -n, rest: 2 ** -PLACES },
  { name: "1, ¼, ⅑, …", at: (n) => 1 / n ** 2, rest: Math.PI ** 2 / 6 - Array.from({ length: PLACES }, (_, i) => 1 / (i + 1) ** 2).reduce((a, b) => a + b, 0) },
  { name: "1, 1, 1, …", at: () => 1, rest: Infinity },
];
/** The sum of the weights of the first places at which two lists differ. */
export const total = (w: number, differ: boolean[]): number => differ.reduce((s, d, i) => s + (d ? WEIGHTS[w].at(i + 1) : 0), 0);
