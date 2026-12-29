/** The rule "u times the largest ticket, plus v times the average, plus w", for four tickets. */
export type Rule = { u: number; v: number; w: number };

const varLargest = (N: number) => (4 * (N - 4) * (N + 1)) / 150;
const varAverage = (N: number) => ((N - 4) * (N + 1)) / 48;

/** Mean, variance, and the part of the variance that averaging over the draws with the same largest ticket takes away. */
export function judge({ u, v, w }: Rule, N: number) {
  const bias = (u * 4 * (N + 1)) / 5 + (v * (N + 1)) / 2 + w - N;
  const gone = v * v * (varAverage(N) - (25 / 64) * varLargest(N));
  const stays = (u + (5 / 8) * v) ** 2 * varLargest(N);
  return { bias, gone, stays, error: bias * bias + gone + stays };
}
/** The rule after averaging: it uses only the largest ticket. */
export const averaged = ({ u, v, w }: Rule): Rule => ({ u: u + (5 / 8) * v, v: 0, w });
