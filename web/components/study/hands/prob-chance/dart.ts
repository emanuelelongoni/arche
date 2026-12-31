export type Dart = { a: number; b: number; tosses: number; word: string };

/** Halve the stick from 0 to 1 by tosses until p is not in the piece [a, b) any more. Heads (true) is the right half. */
export function step(d: Dart, heads: boolean): Dart {
  const m = (d.a + d.b) / 2;
  return heads ? { a: m, b: d.b, tosses: d.tosses + 1, word: d.word + "H" } : { a: d.a, b: m, tosses: d.tosses + 1, word: d.word + "T" };
}
export const START: Dart = { a: 0, b: 1, tosses: 0, word: "" };
/** Yes if the piece is to the left of p, no if it is to the right, null as long as p is in it. */
export const answer = (d: Dart, p: number) => (d.b <= p ? true : d.a > p ? false : null);

/** Many darts at once: how often yes, and how many tosses in all. */
export function many(p: number, runs: number, coin: () => boolean) {
  let [yes, tosses] = [0, 0];
  for (let i = 0; i < runs; i++) {
    let d = START;
    while (answer(d, p) === null) d = step(d, coin());
    if (answer(d, p)) yes++;
    tosses += d.tosses;
  }
  return { yes, tosses };
}
