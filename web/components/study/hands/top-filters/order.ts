// The numbers ±1/n^p, a finite set {1, …, m} of them, and what further terms can still do to its sum.

export const term = (n: number, p: number, signs: boolean) => (signs && n % 2 === 0 ? -1 : 1) / n ** p;
/** The sum of the first m terms, and the sums of the positive and of the negative ones among the next `more` terms. */
export function reach(p: number, signs: boolean, m: number, more: number) {
  let [sum, up, down] = [0, 0, 0];
  for (let n = 1; n <= m; n++) sum += term(n, p, signs);
  for (let n = m + 1; n <= m + more; n++) {
    const a = term(n, p, signs);
    if (a > 0) up += a;
    else down += a;
  }
  return { sum, up, down };
}
