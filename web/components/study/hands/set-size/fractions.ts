/** The tree of Calkin and Wilf, exactly. A fraction is a pair of positive whole numbers. */
export type F = [number, number];

/** The way back from p/q: subtract the smaller number from the larger one until both are equal. */
export function back([p, q]: F): F[] {
  const way: F[] = [[p, q]];
  while (p !== q) {
    if (p > q) p -= q;
    else q -= p;
    way.push([p, q]);
  }
  return way;
}

/** From the top to p/q: 0 for a step to the left and 1 for a step to the right. */
export const word = (f: F) =>
  back(f)
    .slice(0, -1)
    .map(([p, q]) => (p > q ? "1" : "0"))
    .reverse()
    .join("");

/** The place in the walk: the word with a 1 in front, read in base two. */
export const spot = (f: F) => BigInt("0b1" + word(f));

/** The next number of the walk, 1 / (2⌊x⌋ + 1 − x), for x = p/q. */
export const after = ([p, q]: F): F => [q, (2 * Math.floor(p / q) + 1) * q - p];

/** The number before p/q; only 1/1 has none. */
export const before = ([p, q]: F): F => [(2 * Math.ceil(q / p) - 1) * p - q, p];

/** A text in thirty-two signs, five digits for each, and the place of its word among all words in 0 and 1. */
export const SIGNS = " abcdefghijklmnopqrstuvwxyz.,'-?";
export const spell = (t: string) => [...t].map((c) => SIGNS.indexOf(c).toString(2).padStart(5, "0"));
export const number = (t: string) => BigInt("0b1" + spell(t).join(""));
