// Calculation with one equation a³ = 2. A value p + qa + ra² is written as [p, q, r].

export type Three = [number, number, number];
/** What is left of a polynomial (constant coefficient first) when a³ = 2 is used. */
export const fold = (f: number[]) => f.reduce<Three>((r, c, i) => r.map((n, j) => (i % 3 === j ? n + c * 2 ** Math.floor(i / 3) : n)) as Three, [0, 0, 0]);
/** The value of p + qa + ra² at the root number k, as a point of the plane: k = 0 is the real root, then a third of a turn each. */
export function at([p, q, r]: number[], k: number): [number, number] {
  const c = Math.cbrt(2);
  const [t, u] = [(2 * Math.PI * k) / 3, (4 * Math.PI * k) / 3];
  return [p + q * c * Math.cos(t) + r * c * c * Math.cos(u), q * c * Math.sin(t) + r * c * c * Math.sin(u)];
}
const gcd = (a: number, b: number): number => (b ? gcd(b, a % b) : Math.abs(a));
/** The inverse of p + qa + ra², three whole numbers over one positive one. Not for 0. */
export function inverse([p, q, r]: Three): { top: Three; under: number } {
  const n = p ** 3 + 2 * q ** 3 + 4 * r ** 3 - 6 * p * q * r;
  const top = [p * p - 2 * q * r, 2 * r * r - p * q, q * q - p * r];
  const g = [...top, n].reduce(gcd) * Math.sign(n);
  return { top: top.map((k) => k / g + 0) as Three, under: n / g };
}
