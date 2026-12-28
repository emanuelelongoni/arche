// A continuous function on [0, 1], straight between five points.

export type Knots = number[];
export const value = (k: Knots, x: number) => {
  const i = Math.min(k.length - 2, Math.floor(x * (k.length - 1)));
  const r = x * (k.length - 1) - i;
  return k[i] * (1 - r) + k[i + 1] * r;
};
export type Pair = [number, number];
/** Neighbouring points of which the function goes up, and others of which it goes down, or two with the same value. */
export function pairs(k: Knots): { up: Pair | null; down: Pair | null; level: Pair | null } {
  const n = k.length - 1;
  const out: { up: Pair | null; down: Pair | null; level: Pair | null } = { up: null, down: null, level: null };
  for (let i = 0; i < n; i++) {
    const way = Math.abs(k[i + 1] - k[i]) < 1e-9 ? "level" : k[i + 1] > k[i] ? "up" : "down";
    out[way] ??= [i / n, (i + 1) / n];
  }
  return out;
}
/** The pair on its way from p to q. */
export const walking = (p: Pair, q: Pair, t: number): Pair => [(1 - t) * p[0] + t * q[0], (1 - t) * p[1] + t * q[1]];
/** A moment at which both points have the same value. The first pair goes up and the last one down, or the other way round. */
export function meeting(k: Knots, p: Pair, q: Pair): number {
  const h = (t: number) => {
    const [x, y] = walking(p, q, t);
    return value(k, y) - value(k, x);
  };
  let [a, b] = [0, 1];
  const sign = h(0) > 0;
  for (let i = 0; i < 60; i++) {
    const m = (a + b) / 2;
    if (h(m) > 0 === sign) a = m;
    else b = m;
  }
  return (a + b) / 2;
}

/** The least upper bound, and the points at which it is taken, if the ends may be missing and the value at 1/2 may be moved to 0. */
export function best(k: Knots, left: boolean, right: boolean, moved: boolean) {
  const sup = Math.max(...k);
  const n = k.length - 1;
  const tops = k.flatMap((v, i) => (v === sup ? [i / n] : []));
  const allowed = (x: number) => !(x === 0 && !left) && !(x === 1 && !right) && !(x === 1 / 2 && moved && sup > 0);
  // A level piece at the top contains points inside.
  const level = k.findIndex((v, i) => i < n && v === sup && k[i + 1] === sup);
  const at = tops.find(allowed) ?? (level >= 0 ? (level + 1 / 2) / n : null);
  return { sup, at, runs: at === null ? tops : [] };
}
