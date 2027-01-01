export type Dart = { a: number; b: number; tosses: number; word: string };

/** Halve the stick from 0 to 1 by tosses until p is not in the piece [a, b) any more. Heads (true) is the right half. */
export function step(d: Dart, heads: boolean): Dart {
  const m = (d.a + d.b) / 2;
  return heads ? { a: m, b: d.b, tosses: d.tosses + 1, word: d.word + "H" } : { a: d.a, b: m, tosses: d.tosses + 1, word: d.word + "T" };
}
export const START: Dart = { a: 0, b: 1, tosses: 0, word: "" };
/** Yes if the piece is to the left of p, no if it is to the right, null as long as p is in it. */
export const answer = (d: Dart, p: number) => (d.b <= p ? true : d.a > p ? false : null);

/** Up to here the machine compares rightly: all ends of pieces are exact, and no end lies between a mark that the reader can choose and the rounded number that stands for it (at 50 tosses this fails for 0.54). A dart that is still open then (a chance of one in 2^49) is given up, and it does not count. */
export const LIMIT = 49;

/** Many darts at once: how often yes, and how many tosses in all. */
export function many(p: number, runs: number, coin: () => boolean) {
  let [yes, tosses] = [0, 0];
  for (let i = 0; i < runs; ) {
    let d = START;
    while (answer(d, p) === null && d.tosses < LIMIT) d = step(d, coin());
    if (answer(d, p) === null) continue;
    i++;
    if (answer(d, p)) yes++;
    tosses += d.tosses;
  }
  return { yes, tosses };
}
/** The pieces at which the tosses stop, one for each length 1/2, 1/4, 1/8, ... Those with yes lie to the left of p, and their lengths have the sum p. */
export function stops(p: number, n: number) {
  let d = START;
  return Array.from({ length: n }, () => {
    const halves = [step(d, false), step(d, true)];
    const open = halves.findIndex((h) => answer(h, p) === null);
    d = halves[open];
    return { ...halves[1 - open], yes: open === 1 };
  });
}
