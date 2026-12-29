/** The land x² + y²(1 − x)³, and the way out that first walks to (1, y) along the line x = 1. */
export const land = (x: number, y: number) => x * x + y * y * (1 - x) ** 3;
/** How far beyond x = 1 the last part of the way is highest, and how high. */
export function summit(y: number): [number, number] {
  const u = (1 + Math.sqrt(1 + 6 * y * y)) / (3 * y * y);
  return [u, land(1 + u, y)];
}
/** Where beyond the summit the ground comes down to the height of the hollow. */
export function down(y: number) {
  let [a, b] = [summit(y)[0], 1];
  while (land(1 + b, y) > 0) b *= 2;
  for (let i = 0; i < 60; i++) {
    const m = (a + b) / 2;
    if (land(1 + m, y) > 0) a = m;
    else b = m;
  }
  return b;
}

export type P = [number, number];
const minus = (p: P, q: P): P => [p[0] - q[0], p[1] - q[1]];
export const total = (x: P, all: P[]) => all.reduce((s, p) => s + Math.hypot(...minus(x, p)), 0);
/** The unit pull of each village on a point; none if the point is the village. */
export const pulls = (x: P, all: P[]) =>
  all.map((p): P => {
    const v = minus(p, x);
    const l = Math.hypot(...v);
    return l < 1e-9 ? [0, 0] : [v[0] / l, v[1] / l];
  });
export const sum = (v: P[]): P => [v.reduce((s, p) => s + p[0], 0), v.reduce((s, p) => s + p[1], 0)];
/** The best place for the well: a village if the pulls of the others are not stronger than 1 there, otherwise found by weighted means. */
export function best(all: P[]): P {
  for (const p of all) if (Math.hypot(...sum(pulls(p, all))) <= 1) return p;
  let x: P = [sum(all)[0] / all.length, sum(all)[1] / all.length];
  for (let i = 0; i < 3000; i++) {
    const w = all.map((p) => 1 / Math.max(1e-12, Math.hypot(...minus(x, p))));
    const s = w.reduce((a, b) => a + b, 0);
    x = [all.reduce((a, p, j) => a + w[j] * p[0], 0) / s, all.reduce((a, p, j) => a + w[j] * p[1], 0) / s];
  }
  return x;
}
