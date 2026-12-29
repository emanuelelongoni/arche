// A stream a_0 + a_1 e^{-t} + … + a_n e^{-nt} that has the price 0 at n given rates, different and positive.
/** The numbers a_0, …, a_n, with the largest absolute value 1. The price is a product over the rates, divided by p (p + 1) … (p + n). */
export function free(rates: number[]): number[] {
  const n = rates.length;
  const a = Array.from({ length: n + 1 }, (_, j) => {
    const over = rates.reduce((s, r) => s * (-j - r), 1);
    let under = 1;
    for (let k = 0; k <= n; k++) if (k !== j) under *= k - j;
    return over / under;
  });
  const top = Math.max(...a.map(Math.abs));
  return a.map((v) => v / top);
}
export const pays = (a: number[], t: number) => a.reduce((s, v, j) => s + v * Math.exp(-j * t), 0);
export const price = (a: number[], p: number) => a.reduce((s, v, j) => s + v / (p + j), 0);
