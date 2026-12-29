/** A rod whose ends are kept at 0: `v[0]` and the last value are always 0. */
export const PIECES = 20;
export type Way = "old" | "new" | "half";

export const STARTS: { name: string; at: (x: number) => number }[] = [
  { name: "A tent", at: (x) => 1 - Math.abs(2 * x - 1) },
  { name: "One hot place", at: (x) => (Math.abs(x - 0.5) < 0.01 ? 1 : 0) },
  { name: "Hot on the left", at: (x) => (x > 0.01 && x < 0.49 ? 1 : 0) },
];
export const begin = (i: number) => Array.from({ length: PIECES + 1 }, (_, j) => (j % PIECES ? STARTS[i].at(j / PIECES) : 0));

const old = (v: number[], s: number) => v.map((x, j) => (j % (v.length - 1) ? x + s * (v[j - 1] - 2 * x + v[j + 1]) : 0));

/** The new values w with w − s·(second difference of w) = v, by elimination from the left to the right and back. */
export function solve(v: number[], s: number) {
  const n = v.length - 1;
  const c: number[] = [0];
  const d: number[] = [0];
  for (let j = 1; j < n; j++) {
    const m = 1 + 2 * s - s * c[j - 1];
    c[j] = s / m;
    d[j] = (v[j] + s * d[j - 1]) / m;
  }
  const w = Array<number>(n + 1).fill(0);
  for (let j = n - 1; j > 0; j--) w[j] = d[j] + c[j] * w[j + 1];
  return w;
}

export const pass = (way: Way, v: number[], s: number) => (way === "old" ? old(v, s) : way === "new" ? solve(v, s) : solve(old(v, s / 2), s / 2));
export function after(way: Way, v: number[], s: number, n: number) {
  for (let i = 0; i < n; i++) v = pass(way, v, s);
  return v;
}
