/** The mathematics of the tools on rings over a smaller ring. */

export type Root = { re: number; im: number };

/** The roots of a·y² + b·y + c, fewer if leading coefficients are 0. `null` means that every y is a root. */
export function roots([a, b, c]: number[]): Root[] | null {
  if (a === 0) return b === 0 ? (c === 0 ? null : []) : [{ re: -c / b + 0, im: 0 }];
  const d = b * b - 4 * a * c;
  if (d === 0) return [{ re: -b / (2 * a) + 0, im: 0 }];
  const s = Math.sqrt(Math.abs(d));
  if (d < 0) return [1, -1].map((e) => ({ re: -b / (2 * a) + 0, im: (e * s) / (2 * a) }));
  // Without subtracting nearly equal numbers.
  const q = -(b + (b < 0 ? -s : s)) / 2;
  return [q / a, c / q].map((re) => ({ re: re + 0, im: 0 }));
}

/** Curves as equations for y above a given x. */
export const ABOVE: { name: string; eq: (x: number) => number[]; x: (y: number) => number }[] = [
  { name: "xy = 1", eq: (x) => [0, x, -1], x: (y) => 1 / y },
  { name: "xy² − y + 1 = 0", eq: (x) => [x, -1, 1], x: (y) => (y - 1) / (y * y) },
  { name: "y² + xy − 1 = 0", eq: (x) => [1, x, -1], x: (y) => (1 - y * y) / y },
];

/** Curves as equations for y on the ray x = u + c·y. */
export const RAYS: { name: string; at: (x: number, y: number) => number; eq: (u: number, c: number) => number[] }[] = [
  { name: "xy = 1", at: (x, y) => x * y - 1, eq: (u, c) => [c, u, -1] },
  { name: "y = x²", at: (x, y) => x * x - y, eq: (u, c) => [c * c, 2 * u * c - 1, u * u] },
  { name: "x² + y² = 1", at: (x, y) => x * x + y * y - 1, eq: (u, c) => [c * c + 1, 2 * u * c, u * u - 1] },
];

/** A curve given by one number, and two fractions on it. */
export const CURVES = [
  { name: "y² = x³", at: (s: number) => [s * s, s ** 3], slope: (s: number) => s, steep: (s: number) => (s ? 1 / s : null), special: [0] },
  { name: "y² = x²(x + 1)", at: (t: number) => [t * t - 1, t ** 3 - t], slope: (t: number) => t, steep: (t: number) => (t * t === 1 ? null : t / (t * t - 1)), special: [1, -1] },
];

type P = [number, number];
/** Groups that act on the plane, with enough invariants to tell the orbits apart. */
export const GROUPS: { name: string; orbit: (p: P) => P[]; names: string[]; values: (p: P) => number[] }[] = [
  { name: "both signs", orbit: ([x, y]) => [[x, y], [-x, -y]], names: ["x²", "xy", "y²"], values: ([x, y]) => [x * x, x * y, y * y] },
  { name: "quarter turns", orbit: ([x, y]) => [[x, y], [-y, x], [-x, -y], [y, -x]], names: ["x² + y²", "x²y²", "x³y − xy³"], values: ([x, y]) => [x * x + y * y, x * x * y * y, x ** 3 * y - x * y ** 3] },
  { name: "exchange", orbit: ([x, y]) => [[x, y], [y, x]], names: ["x + y", "xy"], values: ([x, y]) => [x + y, x * y] },
];
export const distinct = (ps: P[]) => ps.filter((p, i) => ps.findIndex((q) => q[0] === p[0] && q[1] === p[1]) === i);
