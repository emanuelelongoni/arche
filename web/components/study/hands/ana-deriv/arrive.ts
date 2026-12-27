// More and more terms at the centre 0: three functions whose errors behave in three ways, and what is known of the error.

export const NAMES = ["sin x", "eˣ", "1/(1 + x²)", "e^(−1/x²)"];
export const VALUE: ((x: number) => number)[] = [Math.sin, Math.exp, (x) => 1 / (1 + x * x), (x) => (x === 0 ? 0 : Math.exp(-1 / (x * x)))];

/** The coefficient of x^k in the Taylor series at 0. */
export function coefficient(i: number, k: number): number {
  if (i === 3) return 0;
  if (i === 2) return k % 2 ? 0 : k % 4 ? -1 : 1;
  let c = 1;
  for (let j = 2; j <= k; j++) c /= j;
  return i === 1 ? c : k % 2 ? (k % 4 === 1 ? c : -c) : 0;
}

export function polynomial(i: number, n: number, x: number): number {
  let s = 0;
  for (let k = n; k >= 0; k--) s = s * x + coefficient(i, k);
  return s;
}

/** |x|^k / k! */
const term = (x: number, k: number) => {
  let v = 1;
  for (let j = 1; j <= k; j++) v *= Math.abs(x) / j;
  return v;
};

/**
 * A number that the size of the error of sin x (0) or e^x (1) does not exceed. For the sine every polynomial of an odd
 * degree is also the one of the next degree.
 */
export const bound = (i: 0 | 1, n: number, x: number) => (i ? Math.max(1, Math.exp(x)) * term(x, n + 1) : term(x, n % 2 ? n + 2 : n + 1));

/** Whether a higher degree still makes the bound larger. Once it does not, the bound only sinks. */
export const grows = (i: 0 | 1, n: number, x: number) => Math.max(bound(i, n + 1, x), bound(i, n + 2, x)) > bound(i, n, x) * (1 + 1e-12);

/** The exact error for 1/(1 + x^2) (2) and for the flat function (3). */
export function exact(i: 2 | 3, n: number, x: number): number {
  if (i === 3) return VALUE[3](x);
  const m = Math.floor(n / 2);
  return ((m % 2 ? 1 : -1) * x ** (2 * m + 2)) / (1 + x * x);
}
