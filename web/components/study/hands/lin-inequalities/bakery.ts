/** The bakery: two supplies, two products. Points are given in halves, so that everything stays exact. */
export type P = [number, number];
export const VALUE: P = [3, 5];
/** Does a plan stay within the supplies? */
export const plan = ([x, y]: P, [h, k]: P) => x >= 0 && y >= 0 && x + y <= h && x + 3 * y <= k;
/** Are the prices so high that no product earns more than its supplies? */
export const fair = ([p, q]: P) => p >= 0 && q >= 0 && p + q >= VALUE[0] && p + 3 * q >= VALUE[1];
export const value = ([x, y]: P) => VALUE[0] * x + VALUE[1] * y;
export const bound = ([p, q]: P, [h, k]: P) => h * p + k * q;
