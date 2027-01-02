// The mathematics of the pieces.

// Sheets: the ratio of the long side to the short one
export const shape = (r) => Math.max(r, 1 / r);
export const moves = { fold: (r) => shape(r / 2), cut: (r) => shape(r - 1), add: (r) => 1 + 1 / r };

// Operators of the plane: a turn (s, w) and a mirror (p, q)
export const parts = ([a, b, c, d]) => ({ s: (a + d) / 2, p: (a - d) / 2, q: (b + c) / 2, w: (c - b) / 2 });
export const table = ({ s, p, q, w }) => [s + p, q - w, q + w, s - p];
export const act = ([a, b, c, d], [x, y]) => [a * x + b * y, c * x + d * y];
/** The angles between 0 and pi of the kept lines, when there are finitely many. */
export function lines(t) {
  const { p, q, w } = parts(t), m = Math.hypot(p, q);
  if (m === 0 || Math.abs(w) > m) return [];
  const al = Math.atan2(q, p) / 2, b = Math.asin(-w / m), pi = Math.PI, into = (x) => ((x % pi) + pi) % pi;
  return Math.abs(w) === m ? [into(al - b / 2)] : [into(al - b / 2), into(al - (pi - b) / 2)];
}
export const keeps = (t) => { const { p, q, w } = parts(t); return w * w <= p * p + q * q; };
export const bell = () => Math.sqrt(-2 * Math.log(1 - Math.random())) * Math.cos(2 * Math.PI * Math.random());

// Balls in two boxes, and fish in a pond
export const draw = (k, n) => (Math.random() < k / n ? k - 1 : k + 1);
export const year = (x, N) => { let y = 0; for (let i = 0; i < N; i++) y += Math.random() < x / N; return y; };

// Subspaces of the columns with n entries modulo 2. A vector is a number, a subspace the sorted list of its vectors.
export function subspaces(n) {
  const all = new Map([["0", [0]]]), todo = [[0]];
  while (todo.length) {
    const U = todo.pop();
    for (let v = 1; v < 1 << n; v++) if (!U.includes(v)) {
      const W = [...U, ...U.map((u) => u ^ v)].sort((a, b) => a - b), key = W.join();
      if (!all.has(key)) all.set(key, W), todo.push(W);
    }
  }
  return [...all.values()];
}
/** T is a list of rows; bit j of v is its entry j. */
export const image = (T, v) => T.reduce((r, row, i) => r | ((row.reduce((s, x, j) => s ^ (x & (v >> j)), 0) & 1) << i), 0);
export function kept(T, list) {
  const n = T.length, out = Array(n + 1).fill(0), im = Array.from({ length: 1 << n }, (_, v) => image(T, v));
  for (const U of list) { const S = new Set(U); if (U.every((u) => S.has(im[u]))) out[Math.log2(U.length)]++; }
  return out;
}
