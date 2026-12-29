// The table of coins and debts, the staircase of the game with the coin, and the heaps of the generous bank.

/** What lies in row j and column k. With `less` the entries of the row j are 1/2^j times those of the first table. */
export const entry = (j: number, k: number, less: boolean) => (k === j ? 1 : k === j + 1 ? -1 : 0) * (less ? 1 / 2 ** j : 1);
/** The first m rows and n columns: what they are worth, and the sizes in them. */
export function piece(m: number, n: number, less: boolean) {
  let [worth, sizes] = [0, 0];
  for (let j = 1; j <= m; j++)
    for (let k = 1; k <= n; k++) {
      worth += entry(j, k, less);
      sizes += Math.abs(entry(j, k, less));
    }
  return { worth, sizes };
}
/** The chance that the game ends with the throw n. The throws are independent, each with the chance h for heads. */
export const lasts = (h: number, n: number) => h * (1 - h) ** (n - 1);
/** The chance that the throw k takes place. */
export const takes = (h: number, k: number) => (1 - h) ** (k - 1);

/** The strips after number i, all together: by rows n h q^(n-1) for n > i, by columns q^(k-1) for k > i, with q = 1 - h. */
export const rest = (h: number, i: number, rows: boolean) => (1 - h) ** i * (rows ? i + 1 / h : 1 / h);

/** The heap number k in (1 + x/n)^n. */
export function heap(n: number, k: number, x: number): number {
  let v = 1;
  for (let i = 0; i < k; i++) v *= (((n - i) / n) * x) / (i + 1);
  return v;
}
/** Where it goes, and with |x| the ceiling over it. */
export function goal(k: number, x: number): number {
  let v = 1;
  for (let i = 1; i <= k; i++) v *= x / i;
  return v;
}
