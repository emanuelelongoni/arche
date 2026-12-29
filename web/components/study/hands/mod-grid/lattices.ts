import { gcd } from "../numbers.ts";

export type Vec = readonly [number, number];
export const cross = (v: Vec, w: Vec) => v[0] * w[1] - v[1] * w[0];
const mod = (a: number, n: number) => ((a % n) + n) % n;
const sum = (k: number, v: Vec, l: number, w: Vec): Vec => [k * v[0] + l * w[0], k * v[1] + l * w[1]];

/** g = ua + vb with the greatest common divisor g ≥ 0. */
export function bezout(a: number, b: number): [g: number, u: number, v: number] {
  if (!b) return [Math.abs(a), a < 0 ? -1 : 1, 0];
  const [g, u, v] = bezout(b, a % b);
  return [g, v, u - Math.trunc(a / b) * v];
}

/** The set of all sums of whole multiples of some vectors: `flat` ≥ 0 generates its part on the first axis, and `low` is an element in the lowest row above it, if there is one. */
export type Rows = { flat: number; low: Vec | null };
export function rows(gens: readonly Vec[]): Rows {
  let flat = 0;
  let low: Vec | null = null;
  for (const w of gens) {
    if (!w[1]) flat = gcd(flat, w[0]);
    else if (!low) low = w;
    else {
      const [c, u, v]: [number, number, number] = bezout(low[1], w[1]);
      flat = gcd(flat, cross(low, w) / c);
      low = sum(u, low, v, w);
    }
    if (low && low[1] < 0) low = [-low[0], -low[1]];
    if (low && flat) low = [mod(low[0], flat), low[1]];
  }
  return { flat, low };
}
export function reached({ flat, low }: Rows, p: Vec): boolean {
  const k = low ? p[1] / low[1] : 0;
  if (!Number.isInteger(k) || (!low && p[1])) return false;
  const rest = p[0] - (low ? k * low[0] : 0);
  return flat ? rest % flat === 0 : rest === 0;
}

const NEAR: Vec[] = [];
for (let a = -40; a <= 40; a++) for (let b = -40; b <= 40; b++) NEAR.push([a, b]);
const size = (v: Vec) => v[0] ** 2 + v[1] ** 2;
NEAR.sort((v, w) => size(v) - size(w) || w[1] - v[1] || w[0] - v[0]);

/** Axes that fit two moves: a₁y₁ and a₂y₂ generate the same points, and a₁ divides a₂. No axes if the moves lie on one line. */
export function box(v: Vec, w: Vec): { y1: Vec; y2: Vec; a1: number; a2: number } | null {
  const e = Math.abs(cross(v, w));
  if (!e) return null;
  const a1 = [...v, ...w].reduce(gcd, 0);
  const all = rows([v, w]);
  const y1 = NEAR.find((p) => gcd(p[0], p[1]) === 1 && reached(all, [a1 * p[0], a1 * p[1]]))!;
  const y2 = NEAR.find((p) => cross(y1, p) === 1)!;
  return { y1, y2, a1, a2: e / a1 };
}

/** A system Ax = b, by the columns of A, which generate the reachable right sides. */
export type System = { name: string; columns: readonly Vec[] };
export const SYSTEMS: System[] = [
  { name: "from above", columns: [[1, 3], [2, 2], [3, 1]] },
  { name: "2x = p, 3y = q", columns: [[2, 0], [0, 3]] },
  { name: "2x + 4y = p, 4x + 2y = q", columns: [[2, 4], [4, 2]] },
];
/** Every system here has a solution in fractions. */
export function solve({ columns }: System, b: Vec) {
  const { flat, low } = rows(columns);
  const { y1, y2, a1, a2 } = box([flat, 0], low!)!;
  // b in the fitting axes, whose matrix has the determinant 1.
  const c1 = cross(b, y2);
  const c2 = cross(y1, b);
  const rests: [a: number, c: number, row: Vec][] = [
    [a1, c1, [y2[1], -y2[0]]],
    [a2, c2, [-y1[1], y1[0]]],
  ];
  const broken = rests.find(([a, c]) => c % a);
  const modulo = (n: number) => rests.every(([a, c]) => c % gcd(a, n) === 0);
  if (broken) {
    // Of the two rows with opposite signs the one with a positive right side.
    const sign = Math.sign(broken[1]);
    const [a, c, row] = [broken[0], sign * broken[1], broken[2].map((v) => sign * v || 0) as unknown as Vec];
    const left = columns.map((v) => (row[0] * v[0] + row[1] * v[1]) / a);
    return { last: a2, modulo, x: null, proof: { row, over: a, left, right: c } };
  }
  return { last: a2, modulo, x: smallest(columns, b), proof: null };
}
/** A solution with small numbers. It exists whenever this is called. */
function smallest(columns: readonly Vec[], b: Vec): number[] {
  const free = columns[2] ?? ([0, 0] as Vec);
  const e = cross(columns[0], columns[1]);
  for (let k = 0; k <= 60; k++)
    for (const z of k && columns[2] ? [k, -k] : [k]) {
      const r = sum(1, b, -z, free);
      const x = cross(r, columns[1]) / e;
      const y = cross(columns[0], r) / e;
      if (Number.isInteger(x) && Number.isInteger(y)) return columns[2] ? [x, y, z] : [x, y];
    }
  throw new Error("no solution");
}

/** The greatest common divisors of the entries and of the 2 × 2 minors of a matrix with one or two rows. */
export function divisors(m: readonly (readonly number[])[]): [number, number | null] {
  const one = m.flat().reduce(gcd, 0);
  if (m.length < 2) return [one, null];
  let two = 0;
  m[0].forEach((_, i) => m[0].forEach((_, j) => j > i && (two = gcd(two, m[0][i] * m[1][j] - m[0][j] * m[1][i]))));
  return [one, two];
}
/** Diagonal, and each entry divides the next. */
export function finished(m: readonly (readonly number[])[]) {
  const d = m.map((r, i) => r[i]);
  return m.every((r, i) => r.every((v, j) => i === j || !v)) && d.every((v, i) => !i || (d[i - 1] ? v % d[i - 1] === 0 : v === 0));
}
