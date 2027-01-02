/** Products of two vectors in coordinates, minors, and the lines that meet three edges of a cube. */
export type V3 = [number, number, number];
export const PAIRS = [[0, 1], [0, 2], [1, 2]] as const;
export const minor = (v: number[], w: number[], [i, j]: readonly [number, number]) => v[i] * w[j] - v[j] * w[i];
export const wedge = (v: number[], w: number[]) => PAIRS.map((p) => minor(v, w, p));
export const minors = (A: number[][]) => PAIRS.map((r) => PAIRS.map((c) => A[r[0]][c[0]] * A[r[1]][c[1]] - A[r[0]][c[1]] * A[r[1]][c[0]]));
export const det3 = (A: number[][]) => {
  const M = minors(A);
  return A[0][0] * M[2][2] - A[0][1] * M[2][1] + A[0][2] * M[2][0];
};

/** A point of space on the page, seen from above and in front. */
export const iso = (x: number, y: number, z: number, s = 20): [number, number] => [(y - x) * 0.87 * s, (x + y) * 0.45 * s - z * s];
export const way = (ps: [number, number][], closed = false) => `M${ps.map((p) => p.map((c) => +c.toFixed(1)).join(" ")).join("L")}${closed ? "Z" : ""}`;

/** The six coordinates over the field with two elements, in the order 12, 13, 14, 34, 24, 23. */
export const NAMES = ["12", "13", "14", "34", "24", "23"];
export const isPlane = (p: number[]) => (p[0] * p[3] + p[1] * p[4] + p[2] * p[5]) % 2 === 0;
const vec = (n: number) => [1, 2, 4, 8].map((b) => (n & b ? 1 : 0));
const product = (v: number[], w: number[]) => NAMES.map((n) => (v[+n[0] - 1] * w[+n[1] - 1] + v[+n[1] - 1] * w[+n[0] - 1]) % 2);
/** The three vectors of the plane, as strings of four digits, or nothing. */
export function plane(p: number[]) {
  for (let i = 1; i < 16; i++)
    for (let j = i + 1; j < 16; j++) if (product(vec(i), vec(j)).join() === p.join()) return [i, j, i ^ j].map((n) => vec(n).join(""));
  return null;
}

/** Two forces: the first (1, 0, 0) at the origin, the second G at the height h. Total force, total moment, and their inner product. */
export function forces(G: V3, h: number) {
  const F: V3 = [1 + G[0], G[1], G[2]];
  const M: V3 = [0 - h * G[1], h * G[0], 0];
  return { F, M, dot: F[0] * M[0] + F[1] * M[1] + F[2] * M[2] };
}
export function verdict(G: V3, h: number) {
  const { F, M, dot } = forces(G, h);
  if (dot) return "two";
  return F.some(Boolean) ? "one" : M.some(Boolean) ? "couple" : "nothing";
}

/** The points on the three edges, and on the line t(1, 1, c). */
export const onEdges = (a: number): [V3, V3, V3] => [[a, 0, 1], [1, (a - 1) / a, 0], [0, 1, 1 / (1 - a)]];
export const surface = ([x, y, z]: number[]) => x * y + y * z + z * x - x - y - z + 1;
/** Where t(1, 1, c) meets the surface of the lines. */
export function meets(c: number) {
  const [A, B, D] = [1 + 2 * c, -2 - c, c * c - 4 * c];
  if (Math.abs(A) < 1e-9) return [-1 / B];
  if (D < -1e-9) return [];
  const r = Math.sqrt(Math.max(0, D));
  return D < 1e-9 ? [-B / 2 / A] : [(-B - r) / 2 / A, (-B + r) / 2 / A];
}
/** The parameter a of the line of the family through a point of the surface: the point, L1 and L2 lie on one line. */
export const through = ([x, , z]: number[]) => (Math.abs(z) > 1e-9 ? (x + z - 1) / z : Infinity);
