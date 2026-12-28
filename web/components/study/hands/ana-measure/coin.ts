/** How much better a coin with the chance p of heads explains a list with so many heads and tails than a fair one, as a logarithm. */
export const logRatio = (p: number, heads: number, tails: number) => heads * Math.log(2 * p) + tails * Math.log(2 * (1 - p));
/** The chance that it was this coin, if each of the two was taken with the chance 1/2. */
export const chance = (log: number) => 1 / (1 + Math.exp(-log));
