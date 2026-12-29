/** Polynomials with whole coefficients, the constant term first. */
export type Poly = readonly number[];
export type Matrix = readonly (readonly number[])[];

export const trim = (p: Poly): number[] => {
  const out = p.map((c) => c || 0);
  while (out.length && !out[out.length - 1]) out.pop();
  return out;
};
/** The degree, and −1 for the polynomial 0. */
export const degree = (p: Poly) => trim(p).length - 1;
export const add = (p: Poly, q: Poly, k = 1) => trim(Array.from({ length: Math.max(p.length, q.length) }, (_, i) => (p[i] ?? 0) + k * (q[i] ?? 0)));
export const times = (p: Poly, q: Poly) => {
  const out: number[] = Array(Math.max(0, p.length + q.length - 1)).fill(0);
  p.forEach((a, i) => q.forEach((b, j) => (out[i + j] += a * b)));
  return trim(out);
};

/** Two equations for two functions: entry [i][j] stands before the j-th function in the i-th equation. */
export type Pair = readonly (readonly [Poly, Poly])[];
export function constants(s: Pair) {
  const det = add(times(s[0][0], s[1][1]), times(s[0][1], s[1][0]), -1);
  const orders = s.map((r) => Math.max(...r.map(degree)));
  const top = s.map((r, i) => r.map((p) => p[orders[i]] ?? 0));
  return { det, free: degree(det), orders, top, topDet: top[0][0] * top[1][1] - top[0][1] * top[1][0] };
}

export const det3 = (m: Matrix) =>
  m[0][0] * (m[1][1] * m[2][2] - m[1][2] * m[2][1]) - m[0][1] * (m[1][0] * m[2][2] - m[1][2] * m[2][0]) + m[0][2] * (m[1][0] * m[2][1] - m[1][1] * m[2][0]);
export const product = (a: Matrix, b: Matrix) => a.map((r) => b[0].map((_, j) => r.reduce((s, v, k) => s + v * b[k][j], 0)));
export const transpose = (a: Matrix) => a[0].map((_, j) => a.map((r) => r[j]));

/** The greatest common divisors of the 1 × 1, 2 × 2 and 3 × 3 minors of tI − A for a 3 × 3 matrix of whole numbers. */
export function minorDivisors(a: Matrix): [Poly, Poly, Poly] {
  const trace = a[0][0] + a[1][1] + a[2][2];
  const pairs = [[0, 1], [0, 2], [1, 2]].reduce((s, [i, j]) => s + a[i][i] * a[j][j] - a[i][j] * a[j][i], 0);
  const whole: Poly = [-det3(a) || 0, pairs, -trace || 0, 1];
  // The divisor for size 2 vanishes at λ exactly if A − λI has at most the rank 1. Such a λ is whole, and no larger than a sum of a row.
  const far = Math.max(...a.map((r) => r.reduce((s, v) => s + Math.abs(v), 0)));
  for (let l = -far; l <= far; l++) {
    const b = a.map((r, i) => r.map((v, j) => v - (i === j ? l : 0)));
    if (b.every((r) => r.every((v) => !v))) return [[-l || 0, 1], [l * l, -2 * l || 0, 1], whole];
    const flat = b.every((r, i) => b.every((s, k) => k <= i || r.every((v, j) => r.every((_, m) => v * s[m] === r[m] * s[j]))));
    if (flat) return [[1], [-l || 0, 1], whole];
  }
  return [[1], [1], whole];
}

/** An invertible symmetric matrix S of whole numbers with SA = AᵀS. */
export function carrier(a: Matrix): number[][] {
  // The unknowns are s₁₁, s₂₂, s₃₃, s₁₂, s₁₃, s₂₃, and SA must be symmetric.
  const at = [[0, 3, 4], [3, 1, 5], [4, 5, 2]];
  const eqs = [[0, 1], [0, 2], [1, 2]].map(([i, j]) => {
    const e: number[] = Array(6).fill(0);
    for (let k = 0; k < 3; k++) {
      e[at[i][k]] += a[k][j];
      e[at[j][k]] -= a[k][i];
    }
    return e;
  });
  const basis = kernel(eqs, 6);
  const matrix = (s: number[]) => at.map((r) => r.map((k) => s[k]));
  for (let reach = 1; reach < 4; reach++) {
    let best: number[] | null = null;
    const go = (i: number, s: number[]) => {
      if (i === basis.length) {
        if (det3(matrix(s)) && (!best || weight(s) < weight(best))) best = s;
        return;
      }
      for (let k = -reach; k <= reach; k++) go(i + 1, s.map((v, j) => v + k * basis[i][j]));
    };
    go(0, Array(6).fill(0));
    if (best) return matrix((best as number[])[(best as number[]).findIndex((v) => v)] < 0 ? (best as number[]).map((v) => -v || 0) : best);
  }
  throw new Error("no carrier");
}
const weight = (s: number[]) => s.reduce((t, v) => t + v * v, 0);

/** A basis of the solutions of homogeneous equations, each with whole entries without a common divisor. */
export function kernel(eqs: readonly (readonly number[])[], n: number): number[][] {
  const m = eqs.map((e) => [...e]);
  const pivots: number[] = [];
  const gcd = (a: number, b: number): number => (b ? gcd(b, a % b) : Math.abs(a));
  const lower = (r: number[]) => {
    const g = r.reduce(gcd, 0) || 1;
    return r.map((v) => v / g || 0);
  };
  for (let c = 0; c < n && pivots.length < m.length; c++) {
    const r = pivots.length;
    const p = m.findIndex((e, i) => i >= r && e[c]);
    if (p < 0) continue;
    [m[r], m[p]] = [m[p], m[r]];
    m.forEach((e, i) => i !== r && e[c] && (m[i] = lower(e.map((v, j) => v * m[r][c] - m[r][j] * e[c]))));
    pivots.push(c);
  }
  return Array.from({ length: n }, (_, f) => f)
    .filter((f) => !pivots.includes(f))
    .map((f) => {
      const l = pivots.reduce((s, c, i) => (s * Math.abs(m[i][c])) / gcd(s, m[i][c]), 1);
      const x: number[] = Array(n).fill(0);
      x[f] = l;
      pivots.forEach((c, i) => (x[c] = -(m[i][f] * l) / m[i][c]));
      return lower(x);
    });
}
