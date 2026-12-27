/** The hill through the heights at 0, 1, 2, …, with a continuous second derivative that is 0 at both ends. */
export function hill(y: number[]) {
  const n = y.length;
  // Second derivatives at the inner points: M[i−1] + 4M[i] + M[i+1] = 6(y[i−1] − 2y[i] + y[i+1]).
  const [c, d] = [[0], [0]];
  for (let i = 1; i < n - 1; i++) {
    const m = 4 - c[i - 1];
    c.push(1 / m);
    d.push((6 * (y[i - 1] - 2 * y[i] + y[i + 1]) - d[i - 1]) / m);
  }
  const M = Array<number>(n).fill(0);
  for (let i = n - 2; i > 0; i--) M[i] = d[i] - c[i] * M[i + 1];
  const piece = (x: number) => {
    const i = Math.min(n - 2, Math.max(0, Math.floor(x)));
    return [i, x - i] as const;
  };
  const v = (x: number) => {
    const [i, u] = piece(x);
    const w = 1 - u;
    return w * y[i] + u * y[i + 1] + ((w ** 3 - w) * M[i] + (u ** 3 - u) * M[i + 1]) / 6;
  };
  const slope = (x: number) => {
    const [i, u] = piece(x);
    const w = 1 - u;
    return y[i + 1] - y[i] + (-(3 * w * w - 1) * M[i] + (3 * u * u - 1) * M[i + 1]) / 6;
  };
  return { v, slope, end: n - 1 };
}
export type Hill = ReturnType<typeof hill>;

const root = (f: (x: number) => number, a: number, b: number) => {
  if (f(a) === 0) return a;
  if (f(b) === 0) return b;
  const up = f(b) > 0;
  for (let i = 0; i < 60; i++) {
    const m = (a + b) / 2;
    if (f(m) > 0 === up) b = m;
    else a = m;
  }
  return (a + b) / 2;
};
const GRID = 1200;

/** The summits between the two ends: level places at which the hill is higher than on both sides. */
export function summits(h: Hill) {
  const out: number[] = [];
  for (let i = 0; i < GRID; i++) {
    const [a, b] = [(i * h.end) / GRID, ((i + 1) * h.end) / GRID];
    if (h.slope(a) > 0 && h.slope(b) <= 0) out.push(root((x) => -h.slope(x), a, b));
  }
  return out;
}

export type End = { at: number; kind: "turn" | "summit" | "level" | "out" };
const NEAR = 1e-9;
/** How far a body with the energy E gets from x to one side: to a place where it turns, to a level summit or another level place of just this height, or out of the picture. */
export function reach(h: Hill, E: number, x: number, side: 1 | -1): End {
  const all = summits(h);
  const tops = all.filter((s) => Math.abs(h.v(s) - E) < NEAR);
  const wall = (a: number, b: number): End => {
    const w = root((s) => (h.v(s) - E) * side, Math.min(a, b), Math.max(a, b));
    return { at: w, kind: Math.abs(h.slope(w)) < 1e-6 ? "level" : "turn" };
  };
  const step = h.end / GRID;
  let at = x;
  for (;;) {
    const next = at + side * step;
    const top = tops.find((s) => (s - at) * side > -NEAR && (next - s) * side > -NEAR);
    if (top !== undefined) return { at: top, kind: "summit" };
    if (next < 0 || next > h.end) {
      const edge = side > 0 ? h.end : 0;
      return h.v(edge) >= E && at !== edge ? wall(at, edge) : { at: edge, kind: "out" };
    }
    // A summit between two steps can be higher than both.
    const hidden = all.find((s) => (s - at) * side > 0 && (next - s) * side > 0 && h.v(s) > E);
    if (hidden !== undefined) return wall(at, hidden);
    if (h.v(next) >= E) return wall(at, next);
    at = next;
  }
}

/** The time from a to b for the mass 1, where the hill may meet the line at both ends if it is not level there. */
export function time(h: Hill, E: number, a: number, b: number, n = 6000) {
  let sum = 0;
  for (let i = 0; i < n; i++) {
    const u = ((i + 0.5) / n) * Math.PI;
    const s = (a + b) / 2 - ((b - a) / 2) * Math.cos(u);
    sum += (Math.sin(u) * (b - a)) / 2 / Math.sqrt(Math.max(2 * (E - h.v(s)), 1e-300));
  }
  return (sum * Math.PI) / n;
}
