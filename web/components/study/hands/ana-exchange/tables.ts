// The table of coins and debts, the staircase of the game with the coin, and the heaps of the generous bank.

/** What lies in row j and column k. With `less` the row j is worth 1/2^j of the first table. */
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
/** The game ends with the throw n. */
export const lasts = (h: number, n: number) => h * (1 - h) ** (n - 1);
/** The throw k takes place. */
export const takes = (h: number, k: number) => (1 - h) ** (k - 1);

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
