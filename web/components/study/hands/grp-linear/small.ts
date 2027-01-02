// Small matrices, calculated with whole numbers or modulo a prime. Without React, so that a test can read it.

/** All sets of columns, as numbers in binary, whose sum is zero modulo 2. A matrix is a list of rows of 0 and 1. The empty set is left out. */
export function vanishing(rows: number[][]): number[][] {
  const n = rows.length;
  const out: number[][] = [];
  for (let s = 1; s < 1 << n; s++) {
    const set = [...Array(n).keys()].filter((j) => (s >> j) & 1);
    if (rows.every((r) => set.reduce((a, j) => a + r[j], 0) % 2 === 0)) out.push(set);
  }
  return out;
}

export type Vec = [number, number];
/** The matrix with the rows (a, b) and (c, d). */
export type Mat = [number, number, number, number];
export const send = ([a, b, c, d]: Mat, [x, y]: Vec): Vec => [a * x + b * y, c * x + d * y];
export const cross = (v: Vec, w: Vec) => v[0] * w[1] - v[1] * w[0];

/** The matrix, up to a factor, that carries the lines of (1, 0), (0, 1), (1, 1) to the lines of p, q, r. Null if two of them are the same line. */
export function through(p: Vec, q: Vec, r: Vec): Mat | null {
  const [s, t, d] = [cross(r, q), cross(p, r), cross(p, q)];
  if (!s || !t || !d) return null;
  // r = (s p + t q) / d
  return [s * p[0], t * q[0], s * p[1], t * q[1]];
}

/** The tick (a, b, c) → (b, c, ra + sb + tc) on three lamps. */
export const tick = ([r, s, t]: number[], [a, b, c]: number[]) => [b, c, (r * a + s * b + t * c) % 2];
export const PATTERNS = Array.from({ length: 8 }, (_, i) => [(i >> 2) & 1, (i >> 1) & 1, i & 1]);
export const name = (v: number[]) => v.join("");

/** Whether v, gv, g²v span all patterns. */
export function carries(rule: number[], v: number[]) {
  const w = tick(rule, v);
  const u = tick(rule, w);
  const span = new Set(PATTERNS.map(([i, j, k]) => name([0, 1, 2].map((m) => (i * v[m] + j * w[m] + k * u[m]) % 2))));
  return span.size === 8;
}

/** The patterns from v on, until one comes back, and the place where it comes back to. */
export function walk(rule: number[], v: number[]) {
  const seen = [v];
  for (;;) {
    const next = tick(rule, seen[seen.length - 1]);
    const at = seen.findIndex((x) => name(x) === name(next));
    if (at >= 0) return { seen, back: at };
    seen.push(next);
  }
}
