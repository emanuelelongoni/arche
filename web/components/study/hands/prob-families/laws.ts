/** Three exponential families in their natural parameter η. */
export type Law = {
  name: string;
  /** The function A, its slope, which is the mean, and the η for a mean. */
  A: (eta: number) => number;
  mean: (eta: number) => number;
  eta: (mean: number) => number;
  from: number;
  to: number;
};
export const LAWS: Law[] = [
  { name: "a coin", A: (e) => Math.log(1 + Math.exp(e)), mean: (e) => 1 / (1 + Math.exp(-e)), eta: (m) => Math.log(m / (1 - m)), from: -4, to: 4 },
  { name: "a telephone", A: (e) => Math.exp(e), mean: (e) => Math.exp(e), eta: (m) => Math.log(m), from: -3, to: 2.4 },
  { name: "lamps", A: (e) => -Math.log(-e), mean: (e) => -1 / e, eta: (m) => -1 / m, from: -1.4, to: -0.06 },
];

/** The logarithm of the product of the chances or densities, divided by the number of observations, up to a term without η. */
export const hill = (law: Law, average: number, eta: number) => eta * average - law.A(eta);

/** The top of the hill, or null if it has none. Its height is then 0 for the coin and the telephone. */
export const top = (law: Law, average: number) => {
  const eta = law.eta(average);
  return Number.isFinite(eta) ? eta : null;
};
export const highest = (law: Law, average: number) => {
  const eta = top(law, average);
  return eta === null ? 0 : hill(law, average, eta);
};
