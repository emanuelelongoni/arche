/** The smallest n ≥ 1 with n·x = 0 modulo m. */
export const order = (x: number, m: number) => {
  let k = 1;
  while ((k * x) % m) k++;
  return k;
};
/** p(T)v for a table T of two rows. */
export function combined(a: number[][], p: number[], v: number[]) {
  let [w, sum] = [v, [0, 0]];
  for (const c of p) {
    sum = sum.map((s, i) => s + c * w[i] || 0);
    w = a.map((r) => r[0] * w[0] + r[1] * w[1]);
  }
  return sum;
}
