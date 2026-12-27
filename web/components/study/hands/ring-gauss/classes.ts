// The classes of the Gaussian integers modulo z = a + bi.
import { mod, type Num } from "../ring-quadratic/ring.ts";

export const gcd = (a: number, b: number): number => (b ? gcd(b, a % b) : Math.abs(a));
/** The multiples of z have the basis n (an ordinary number) and s + di. Here d is the greatest common divisor of a and b. For z = 0 all is 0. */
export function basis([a, b]: Num) {
  const N = a * a + b * b;
  const d = gcd(a, b);
  if (!N) return { N, n: 0, s: 0, d: 0 };
  const n = N / d;
  // z itself or iz, or a sum of multiples of them, has the imaginary part d.
  for (let s = 0; s < n; s++) if ((s * a + d * b) % N === 0 && (d * a - s * b) % N === 0) return { N, n, s, d };
  throw new Error("no basis");
}
/** One number from each class: the same answer for two numbers exactly if z divides their difference. */
export function rest(z: Num, [x, y]: Num): Num {
  const { n, s, d } = basis(z);
  if (!n) return [x, y];
  const y0 = mod(y, d);
  return [mod(x - ((y - y0) / d) * s, n), y0];
}
/** w = q · z, or null. */
export function quotient([a, b]: Num, [x, y]: Num): Num | null {
  const N = a * a + b * b;
  const [u, v] = [x * a + y * b, y * a - x * b];
  return N && u % N === 0 && v % N === 0 ? [u / N, v / N] : null;
}
