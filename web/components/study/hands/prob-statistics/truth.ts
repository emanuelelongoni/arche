/** Mean over v from 0 to 1, by Simpson's rule. */
const over = (f: (v: number) => number, n = 2000) => {
  let s = f(0) + f(1);
  for (let i = 1; i < n; i++) s += (i % 2 ? 4 : 2) * f(i / n);
  return s / (3 * n);
};

/** For three independent results with the true numbers θ and the variance 1, the mean squared error of each coordinate of (1 − a/‖X‖²)X.
 *  With 1/‖x‖⁴ = ∫ t e^(−t‖x‖²) dt and v = (1 + 2t)^(−1/2) the means of 1/‖X‖² and X_i²/‖X‖⁴ become integrals from 0 to 1. */
export function errors(theta: number[], a: number) {
  const square = theta.reduce((s, t) => s + t * t, 0);
  const fall = (v: number) => Math.exp((-square * (1 - v * v)) / 2);
  const q = over(fall);
  const each = theta.map((t) => {
    const r = over((v) => ((1 - v * v) / 2) * (1 + t * t * v * v) * fall(v));
    return 1 - 2 * a * (q - 2 * r) + a * a * r;
  });
  // The three numbers r add up to q, so the total needs no sum of rounded integrals.
  return { q, each, total: 3 + a * (a - 2) * q };
}
