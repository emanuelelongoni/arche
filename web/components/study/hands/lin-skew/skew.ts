/** Alternating matrices: Pfaffians, pairings, graphs over the field with two elements, and shadows of a ball. */
export type Pair = [number, number];

export function pf(A: number[][]): number {
  const n = A.length;
  if (!n) return 1;
  let s = 0;
  for (let j = 1; j < n; j++) {
    if (!A[0][j]) continue;
    const rest = Array.from({ length: n }, (_, i) => i).filter((i) => i && i !== j);
    s += (j % 2 ? 1 : -1) * A[0][j] * pf(rest.map((r) => rest.map((c) => A[r][c])));
  }
  return s;
}
export const det = (A: number[][]): number => (A.length ? A[0].reduce((s, a, j) => s + (j % 2 ? -1 : 1) * a * det(A.slice(1).map((r) => r.filter((_, k) => k !== j))), 0) : 1);
/** The matrix with the given entries above the diagonal, row by row. */
export function skew(up: number[], n: number) {
  const A = Array.from({ length: n }, () => Array<number>(n).fill(0));
  let k = 0;
  for (let i = 0; i < n; i++) for (let j = i + 1; j < n; j++) [A[i][j], A[j][i]] = [up[k], -up[k++]];
  return A;
}

export const crossings = (ps: Pair[]) => {
  const s = ps.map(([a, b]) => (a < b ? [a, b] : [b, a])).sort((p, q) => p[0] - q[0]);
  let n = 0;
  s.forEach(([, b], i) => s.slice(i + 1).forEach(([c, d]) => (n += +(c < b && b < d))));
  return n;
};
export const sign = (seq: number[]) => (seq.reduce((n, a, i) => n + seq.slice(i + 1).filter((b) => b < a).length, 0) % 2 ? -1 : 1);
export function pairings(xs: number[]): Pair[][] {
  if (!xs.length) return [[]];
  const [a, ...r] = xs;
  return r.flatMap((b) => pairings(r.filter((x) => x !== b)).map((p) => [[a, b] as Pair, ...p]));
}
/** Join i and j. Their old partners become partners of each other. */
export function join(ps: Pair[], i: number, j: number): Pair[] {
  const of = (x: number) => ps.flatMap((p) => (p[0] === x ? [p[1]] : p[1] === x ? [p[0]] : []))[0];
  if (i === j || of(i) === j) return ps;
  const order = (a: number, b: number): Pair => (a < b ? [a, b] : [b, a]);
  return [...ps.filter((p) => !p.includes(i) && !p.includes(j)), order(i, j), order(of(i), of(j))].sort((p, q) => p[0] - q[0]);
}

/** Split off the joined points e and f of a graph. */
export const split = (A: number[][], e: number, f: number) =>
  A.map((r, x) => r.map((v, y) => ([e, f].includes(x) || [e, f].includes(y) ? 0 : (v + A[x][e] * A[y][f] + A[x][f] * A[y][e]) % 2)));
export function rank2(M: number[][]) {
  const A = M.map((r) => [...r]);
  let r = 0;
  for (let c = 0; c < A.length; c++) {
    const p = A.findIndex((row, i) => i >= r && row[c]);
    if (p < 0) continue;
    [A[r], A[p]] = [A[p], A[r]];
    A.forEach((row, i) => i !== r && row[c] && (A[i] = row.map((v, j) => (v + A[r][j]) % 2)));
    r++;
  }
  return r;
}

/** The rows for q1, q2, p1, p2 after stretching q1 by a and q2 by b, their momenta by 1/a and 1/b, and turning places and momenta by the same angle. */
export function rows(a: number, b: number, w: number) {
  const [c, s] = [Math.cos(w), Math.sin(w)];
  return [[c * a, -s * b, 0, 0], [s * a, c * b, 0, 0], [0, 0, c / a, -s / b], [0, 0, s / a, c / b]];
}
const dot = (u: number[], v: number[]) => u.reduce((s, x, i) => s + x * v[i], 0);
export const omega = (u: number[], v: number[]) => u[0] * v[2] - u[2] * v[0] + u[1] * v[3] - u[3] * v[1];
export const area = (u: number[], v: number[]) => Math.sqrt(Math.max(0, dot(u, u) * dot(v, v) - dot(u, v) ** 2));
/** The rim of the shadow of the unit ball under x → (u·x, v·x). */
export function rim(u: number[], v: number[], n = 60): [number, number][] {
  const l = Math.sqrt(dot(u, u));
  const m = dot(u, v) / l;
  const h = area(u, v) / l;
  return Array.from({ length: n }, (_, i) => [l * Math.cos((2 * Math.PI * i) / n), m * Math.cos((2 * Math.PI * i) / n) + h * Math.sin((2 * Math.PI * i) / n)]);
}
