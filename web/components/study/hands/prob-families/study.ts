/** The country of the reading: ill with dust, ill without, healthy with, healthy without. */
export const COUNTRY = [60, 40, 299970, 699930];

/** Shares that a study asks, in the same order. The healthy are counted in parts of 9999. */
export type Shares = [number, number, number, number];
export const seen = (s: Shares) => COUNTRY.map((n, i) => (n * s[i]) / (i < 2 ? 100 : 9999));

export const odds = (ill: number, healthy: number) => ill / healthy;
/** The quotient of the odds in the study, or null if a cell is empty. */
export const quotient = (s: Shares) => {
  const [a, b, c, d] = seen(s);
  return a && b && c && d ? (a * d) / (b * c) : null;
};
/** Whether one factor for all odds leads back to the country. */
export const repaired = (s: Shares) => s.every((x) => x > 0) && s[0] * s[3] === s[1] * s[2];
