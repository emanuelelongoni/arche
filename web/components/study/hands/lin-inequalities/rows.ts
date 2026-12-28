/** Linear inequalities a·x ≤ b with whole numbers, and what follows from them by adding with weights. All exact. */
import { gcd } from "../numbers.ts";

export type Row = { a: number[]; b: number };
/** An inequality and the weights with which it comes from the first ones. */
export type Derived = Row & { y: number[] };
export type Q = { n: number; d: number };

export const add = (rows: Row[], y: number[]): Row => ({
  a: rows[0].a.map((_, j) => rows.reduce((s, r, i) => s + y[i] * r.a[j], 0) + 0),
  b: rows.reduce((s, r, i) => s + y[i] * r.b, 0) + 0,
});
/** Do these weights prove that the inequalities have no common solution? */
export const proves = (rows: Row[], y: number[]) => {
  const s = add(rows, y);
  return y.every((v) => v >= 0) && s.a.every((v) => v === 0) && s.b < 0;
};

const small = (r: Derived): Derived => {
  const g = r.y.reduce(gcd, 0) || 1;
  return { a: r.a.map((v) => v / g + 0), b: r.b / g + 0, y: r.y.map((v) => v / g) };
};
export const quo = (n: number, d: number): Q => {
  const g = gcd(n, d) * Math.sign(d) || 1;
  return { n: n / g + 0, d: d / g };
};
const less = (p: Q, q: Q) => p.n * q.d < q.n * p.d;

/** Remove the unknown with the number k: each lower bound is at most each upper bound. */
export function remove(rows: Derived[], k: number): Derived[] {
  const up = rows.filter((r) => r.a[k] > 0);
  const low = rows.filter((r) => r.a[k] < 0);
  const mixed = up.flatMap((u) =>
    low.map((l) => {
      const [p, q] = [-l.a[k], u.a[k]];
      return small({ a: u.a.map((v, j) => p * v + q * l.a[j] + 0), b: p * u.b + q * l.b, y: u.y.map((v, i) => p * v + q * l.y[i]) });
    }),
  );
  return [...rows.filter((r) => r.a[k] === 0), ...mixed];
}

/** A number between the bounds, as simple as possible: 0, or a whole number near 0, or the bound nearest to 0. */
function between(lo: Q | null, hi: Q | null): Q {
  const zero = { n: 0, d: 1 };
  if ((!lo || !less(zero, lo)) && (!hi || !less(hi, zero))) return zero;
  if (lo && less(zero, lo)) {
    const w = { n: Math.ceil(lo.n / lo.d), d: 1 };
    return !hi || !less(hi, w) ? w : lo;
  }
  const w = { n: Math.floor(hi!.n / hi!.d), d: 1 };
  return !lo || !less(w, lo) ? w : hi!;
}

/** Either a common solution of the inequalities or weights that show that there is none. */
export function decide(rows: Row[]): { x: Q[]; y?: undefined } | { y: number[]; x?: undefined } {
  const n = rows[0].a.length;
  const stages: Derived[][] = [rows.map((r, i) => ({ ...r, y: rows.map((_, j) => (i === j ? 1 : 0)) }))];
  for (let k = 0; k < n; k++) stages.push(remove(stages[k], k));
  const bad = stages[n].filter((r) => r.b < 0);
  if (bad.length) {
    const cost = (r: Derived) => r.y.filter((v) => v).length * 1e6 + r.y.reduce((s, v) => s + v, 0);
    return { y: bad.reduce((p, q) => (cost(q) < cost(p) ? q : p)).y };
  }
  const x: Q[] = Array.from({ length: n }, () => ({ n: 0, d: 1 }));
  for (let k = n - 1; k >= 0; k--) {
    let [lo, hi]: [Q | null, Q | null] = [null, null];
    for (const r of stages[k]) {
      if (!r.a[k]) continue;
      // a_k x_k ≤ b − Σ_{j>k} a_j x_j
      let rest: Q = { n: r.b, d: 1 };
      for (let j = k + 1; j < n; j++) rest = quo(rest.n * x[j].d - r.a[j] * x[j].n * rest.d, rest.d * x[j].d);
      const q = quo(rest.n, rest.d * r.a[k]);
      if (r.a[k] > 0) hi = hi && !less(q, hi) ? hi : q;
      else lo = lo && !less(lo, q) ? lo : q;
    }
    x[k] = between(lo, hi);
  }
  return { x };
}

/** The part of a polygon in which a·x ≤ b. */
export function clip(poly: [number, number][], { a, b }: Row): [number, number][] {
  const f = (p: [number, number]) => a[0] * p[0] + a[1] * p[1] - b;
  return poly.flatMap((p, i) => {
    const q = poly[(i + 1) % poly.length];
    const [s, t] = [f(p), f(q)];
    const cross: [number, number][] = (s < 0 && t > 0) || (s > 0 && t < 0) ? [[p[0] + ((q[0] - p[0]) * s) / (s - t), p[1] + ((q[1] - p[1]) * s) / (s - t)]] : [];
    return s <= 0 ? [p, ...cross] : cross;
  });
}
export const inside = (rows: Row[], x: number[]) => rows.every((r) => r.a.reduce((s, v, j) => s + v * x[j], 0) <= r.b + 1e-9);
