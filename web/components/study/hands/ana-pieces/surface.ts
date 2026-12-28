export type P = [number, number];
/** Surfaces of degree 2: the height, the slope, the greatest second derivative in a direction, and lines of equal height in the square from −1 to 1. */
export const SURFACES: { name: string; u: (p: P) => number; slope: (p: P) => P; M: number; lines: P[][] }[] = [
  { name: "A valley", u: ([x]) => x * x, slope: ([x]) => [2 * x, 0], M: 2, lines: [0, 0.35, -0.35, 0.5, -0.5, 0.61, -0.61, 0.71, -0.71, 0.79, -0.79, 0.87, -0.87, 0.94, -0.94].map((x) => [[x, -1], [x, 1]] as P[]) },
  { name: "A bowl", u: ([x, y]) => (x * x + y * y) / 2, slope: (p) => p, M: 1, lines: [0.35, 0.5, 0.61, 0.71, 0.79, 0.87, 0.94, 1].map((r) => Array.from({ length: 49 }, (_, i) => [r * Math.cos((i * Math.PI) / 24), r * Math.sin((i * Math.PI) / 24)] as P)) },
  { name: "A saddle", u: ([x, y]) => x * y, slope: ([x, y]) => [y, x], M: 1, lines: [[[0, -1], [0, 1]] as P[], [[-1, 0], [1, 0]] as P[], ...[0.1, 0.25, 0.45, 0.7].flatMap((c) => [[1, 1], [-1, -1], [1, -1], [-1, 1]].map(([a, b]) => Array.from({ length: 21 }, (_, i) => c ** (1 - i / 20)).map((x) => [a * x, (b * c) / x] as P)))] },
];

const minus = ([a, b]: P, [c, d]: P): P => [a - c, b - d];
export const long = ([a, b]: P) => Math.hypot(a, b);

/** The slope of the plane through the three points of the surface, or null if the corners lie on a line. */
export function planeSlope(u: (p: P) => number, [p, q, r]: P[]): P | null {
  const [a, b] = [minus(q, p), minus(r, p)];
  const det = a[0] * b[1] - a[1] * b[0];
  if (Math.abs(det) < 1e-9) return null;
  const [s, t] = [u(q) - u(p), u(r) - u(p)];
  return [(s * b[1] - t * a[1]) / det, (t * a[0] - s * b[0]) / det];
}

/** The three angles in degrees. */
export const angles = (t: P[]) =>
  t.map((p, i) => {
    const [a, b] = [minus(t[(i + 1) % 3], p), minus(t[(i + 2) % 3], p)];
    return (Math.atan2(Math.abs(a[0] * b[1] - a[1] * b[0]), a[0] * b[0] + a[1] * b[1]) * 180) / Math.PI;
  });
export const longest = (t: P[]) => Math.max(...t.map((p, i) => long(minus(t[(i + 1) % 3], p))));

/** The greatest error of the slope in the triangle: for a surface of degree 2 it is reached at a corner. */
export function slopeError(k: number, t: P[]) {
  const { u, slope } = SURFACES[k];
  const g = planeSlope(u, t);
  return g && Math.max(...t.map((p) => long(minus(slope(p), g))));
}
/** 2Mh/sin γ for the angle with the greatest sine. */
export const bound = (k: number, t: P[]) => (2 * SURFACES[k].M * longest(t)) / Math.max(...angles(t).map((a) => Math.sin((a * Math.PI) / 180)));
