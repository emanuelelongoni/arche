// A walker in the plane whose velocity goes straight from one given arrow to the next, one second for each.

export type Arrow = [number, number];
export const velocity = (vs: Arrow[], t: number): Arrow => {
  const i = Math.min(vs.length - 2, Math.floor(t));
  return [0, 1].map((c) => vs[i][c] + (t - i) * (vs[i + 1][c] - vs[i][c])) as Arrow;
};
export const position = (vs: Arrow[], t: number): Arrow => {
  const i = Math.min(vs.length - 2, Math.floor(t));
  const s = t - i;
  return [0, 1].map((c) => {
    let x = 0;
    for (let k = 0; k < i; k++) x += (vs[k][c] + vs[k + 1][c]) / 2;
    return x + vs[i][c] * s + ((vs[i + 1][c] - vs[i][c]) * s * s) / 2;
  }) as Arrow;
};
export const average = (vs: Arrow[]): Arrow => position(vs, vs.length - 1).map((c) => c / (vs.length - 1)) as Arrow;
export const long = ([x, y]: Arrow) => Math.hypot(x, y);
/** The largest speed: the speed between two arrows is never larger than at one of them. */
export const fastest = (vs: Arrow[]) => Math.max(...vs.map(long));
/** The first moment at which the velocity is the average one, or null. */
export function when(vs: Arrow[]): number | null {
  const [p, q] = average(vs);
  for (let i = 0; i < vs.length - 1; i++) {
    const [a, b] = [vs[i], vs[i + 1]];
    const [u, v, x, y] = [b[0] - a[0], b[1] - a[1], p - a[0], q - a[1]];
    const n = u * u + v * v;
    const s = n ? (u * x + v * y) / n : 0;
    if (s > -1e-9 && s < 1 + 1e-9 && Math.hypot(x - s * u, y - s * v) < 1e-9) return i + Math.max(0, Math.min(1, s));
  }
  return null;
}
/** Whether all arrows end on one straight line. */
export const inLine = (vs: Arrow[]) => vs.every((a, i) => vs.every((b, j) => vs.every((c, k) => i >= j || j >= k || Math.abs((b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0])) < 1e-9)));
