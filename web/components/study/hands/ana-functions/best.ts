/** Best approximation by polynomials of a given degree: errors that alternate, and how they are levelled. */
export type Fn = (x: number) => number;

/** How far a line over the interval from 0 to 1, with the heights u and v at its ends, is from the square root. Positive: the curve is above the line. */
export function lineErrors(u: number, v: number) {
  const slope = v - u;
  const at = slope > 0.5 ? 1 / (4 * slope * slope) : null;
  const ends = [
    { x: 0, e: -u },
    { x: 1, e: 1 - v },
  ];
  const all = at === null ? ends : [ends[0], { x: at, e: Math.sqrt(at) - u - slope * at }, ends[1]];
  const most = Math.max(...all.map((p) => Math.abs(p.e)));
  return { all, most, worst: all.filter((p) => Math.abs(p.e) > most - 1e-9) };
}

/** The polynomial of degree at most n whose errors at the n + 2 given points have one size h and alternating signs. The error at the first point is h. */
export function levelled(f: Fn, at: number[]) {
  const w = at.map((t, k) => at.reduce((p, s, j) => (j === k ? p : p / (2 * (t - s))), 1));
  const sum = w.reduce((s, v) => s + Math.abs(v), 0);
  const signOf0 = Math.sign(w[0]);
  const h = (signOf0 * w.reduce((s, v, k) => s + v * f(at[k]), 0)) / sum;
  const value = at.map((t, k) => f(t) - (k % 2 ? -h : h));
  const p: Fn = (x) => {
    let above = 0;
    let below = 0;
    for (let k = 0; k < at.length; k++) {
      const d = x - at[k];
      if (Math.abs(d) < 1e-13) return value[k];
      above += (w[k] / d) * value[k];
      below += w[k] / d;
    }
    return above / below;
  };
  return { h, p };
}

/** The top of the error in each stretch in which it keeps its sign, from left to right. */
export function tops(e: Fn, [a, b]: [number, number], parts = 2000) {
  const found: { x: number; e: number }[] = [];
  for (let i = 0; i <= parts; i++) {
    const x = a + ((b - a) * i) / parts;
    const v = e(x);
    if (Math.abs(v) < 1e-13) continue;
    const last = found[found.length - 1];
    if (!last || last.e * v < 0) found.push({ x, e: v });
    else if (Math.abs(v) > Math.abs(last.e)) found[found.length - 1] = { x, e: v };
  }
  const step = (b - a) / parts;
  return found.map((t) => {
    // Between the points of the grid, by halving the step.
    let { x, e: v } = t;
    for (let d = step / 2; d > 1e-9; d /= 2)
      for (const y of [x - d, x + d]) {
        if (y < a || y > b) continue;
        const u = e(y);
        if (u * v > 0 && Math.abs(u) > Math.abs(v)) [x, v] = [y, u];
      }
    return { x, e: v };
  });
}

/** So many tops with alternating signs, the highest one among them. */
export function choose(all: { x: number; e: number }[], many: number) {
  let t = all;
  while (t.length > many) t = Math.abs(t[0].e) < Math.abs(t[t.length - 1].e) ? t.slice(1) : t.slice(0, -1);
  return t.length === many ? t.map((p) => p.x) : null;
}

/** Points to begin with, closer together near the ends. */
export const begin = (n: number, [a, b]: [number, number]) => Array.from({ length: n + 2 }, (_, k) => (a + b) / 2 - ((b - a) / 2) * Math.cos((k * Math.PI) / (n + 1)));

/** The best error for the degree n, between two bounds. */
export function best(f: Fn, n: number, on: [number, number], rounds = 40) {
  let at = begin(n, on);
  let [low, high] = [0, Infinity];
  for (let i = 0; i < rounds; i++) {
    const { h, p } = levelled(f, at);
    const all = tops((x) => f(x) - p(x), on);
    if (!all.length) return { low: 0, high: 0, at };
    low = Math.max(low, Math.abs(h));
    high = Math.min(high, Math.max(...all.map((t) => Math.abs(t.e))));
    if (high - low < 1e-6 * high) break;
    const next = choose(all, n + 2);
    if (!next) break;
    at = next;
  }
  return { low, high, at };
}
