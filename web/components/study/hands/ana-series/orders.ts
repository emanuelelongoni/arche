// Payments 1, 1/3, 1/5, ... taken and 1/2, 1/4, ... given back, in other orders.

/** The head start of the friend after 3n payments over the 2n payments of the reader: the amounts, for 1/k^power. */
export const start = (n: number, power: number) => Array.from({ length: n }, (_, j) => (2 * n + 2 * j + 1) ** -power);
/** The rule: at most the goal, take; more, give back. The denominators with sign, and the sums. */
export function steer(goal: number, steps: number): { terms: number[]; sums: number[] } {
  const [terms, sums]: [number[], number[]] = [[], [0]];
  let [odd, even] = [1, 2];
  for (let i = 0; i < steps; i++) {
    const take = sums[i] <= goal;
    terms.push(take ? odd : -even);
    sums.push(sums[i] + 1 / terms[i]);
    if (take) odd += 2;
    else even += 2;
  }
  return { terms, sums };
}

/** Two sums to be multiplied, by their terms number 0, 1, 2, ... */
export const PAIRS: { a: (k: number) => number; b: (k: number) => number }[] = [
  { a: (k) => 2 ** -k, b: (k) => 2 ** -k },
  { a: (k) => (-2) ** -k, b: (k) => (-1) ** k / Math.sqrt(k + 1) },
  { a: (k) => (-1) ** k / Math.sqrt(k + 1), b: (k) => (-1) ** k / Math.sqrt(k + 1) },
];
/** The products a_i b_k in the square (both up to n) and in the triangle (i + k up to n). */
export function shapes({ a, b }: (typeof PAIRS)[number], n: number): { square: number; triangle: number } {
  let [square, triangle] = [0, 0];
  for (let i = 0; i <= n; i++)
    for (let k = 0; k <= n; k++) {
      const v = a(i) * b(k);
      square += v;
      if (i + k <= n) triangle += v;
    }
  return { square, triangle };
}
