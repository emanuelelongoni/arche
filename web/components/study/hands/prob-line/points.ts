/** Five heights above the places −2, …, 2. */
export const PLACES = [-2, -1, 0, 1, 2];

/** Polynomials of the degrees 0 to 4 that are perpendicular at the five places. */
export const Q: ((x: number) => number)[] = [() => 1, (x) => x, (x) => x * x - 2, (x) => (5 * x ** 3 - 17 * x) / 6, (x) => (35 * x ** 4 - 155 * x * x + 72) / 12];
const SQUARES = Q.map((q) => PLACES.reduce((s, x) => s + q(x) ** 2, 0));

const coefficient = (y: number[], k: number) => PLACES.reduce((s, x, i) => s + Q[k](x) * y[i], 0) / SQUARES[k];

/** The fitted height above x with the terms up to a degree. */
export const height = (y: number[], degree: number, x: number) => Q.slice(0, degree + 1).reduce((s, q, k) => s + coefficient(y, k) * q(x), 0);

/** The sum of the squared errors that this degree leaves. */
export const rest = (y: number[], degree: number) => {
  const s = Q.reduce((t, _, k) => (k > degree ? t + coefficient(y, k) ** 2 * SQUARES[k] : t), 0);
  return s < 1e-9 ? 0 : s;
};

export const slope = (y: number[]) => coefficient(y, 1);

/** The chance that |T| is larger than t, for three degrees of freedom. */
export const beyond3 = (t: number) => {
  const u = Math.abs(t) / Math.sqrt(3);
  return 1 - (2 / Math.PI) * (Math.atan(u) + u / (1 + u * u));
};

/** A model of the degree 1, 2 or 3 against the constants: F, and the chance of a value at least as large if nothing but the constant is needed. */
export function compare(y: number[], degree: 1 | 2 | 3) {
  const [all, left] = [rest(y, 0), rest(y, degree)];
  if (!left) return null;
  const F = (all - left) / degree / (left / (4 - degree));
  const chance = degree === 1 ? beyond3(Math.sqrt(F)) : degree === 2 ? 1 / (1 + F) : F > 0 ? 1 - beyond3(1 / Math.sqrt(F)) : 1;
  return { gain: all - left, left, F, chance };
}

const orders = (n: number): number[][] => (n ? orders(n - 1).flatMap((p) => Array.from({ length: n }, (_, i) => [...p.slice(0, i), n - 1, ...p.slice(i)])) : [[]]);
const ORDERS = orders(5);

/** The slopes of the 120 ways to put the heights on the places. */
export const slopes = (y: number[]) => ORDERS.map((p) => slope(p.map((i) => y[i])));
export const asFar = (y: number[]) => slopes(y).filter((s) => Math.abs(s) >= Math.abs(slope(y)) - 1e-9).length;

/** Places for a line, all heights with the same uncertainty: the average place, the sum of the squared distances from it, and the squared standard deviation of the line above x, in units of σ². */
export function spread(places: number[]) {
  const mean = places.reduce((a, b) => a + b, 0) / places.length;
  const S = places.reduce((s, x) => s + (x - mean) ** 2, 0);
  return { mean, S: S < 1e-9 ? 0 : S, above: (x: number) => 1 / places.length + (x - mean) ** 2 / S };
}
