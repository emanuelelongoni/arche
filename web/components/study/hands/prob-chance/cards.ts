/** Two numbers a < b on two cards, one seen by a fair coin, and T the number of tosses until the first head. */

/** The chance 2^(1-a) - 2^(1-b) that T falls on a, a + 1, ..., b - 1, as a fraction with the denominator 2^(b-1). */
export const between = (a: number, b: number) => ({ n: 2 ** (b - a) - 1, d: 2 ** (b - 1) });

/** The chance of a right word, 1/2 + half of the above. */
export const right = (a: number, b: number) => ({ n: 2 ** (b - 1) + 2 ** (b - a) - 1, d: 2 ** b });

/** One game: which card is seen, how often the coin is tossed, and whether the word is right. */
export function play(a: number, b: number, coin: () => boolean) {
  const seen = coin() ? a : b;
  let t = 1;
  while (!coin() && t < 1000) t++;
  return (seen <= t) === (seen === a);
}
