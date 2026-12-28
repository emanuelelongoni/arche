import { add, mul, q, slope, sub, div, zero, num, type Q } from "../geo-affine/exact.ts";

export type Point = [Q, Q];
/** A line of the glass plane: its slope outside the glass and its height at the glass; an upright one by its place. */
export type Bent = { m: Q; b: Q } | { x: Q };
const inside = (m: Q) => (m.n < 0n ? mul(m, q(2)) : m);
export const over = (l: { m: Q; b: Q }, x: Q) => add(l.b, mul(x.n > 0n ? inside(l.m) : l.m, x));
export function line(p: Point, r: Point): Bent {
  const m = slope(p, r);
  if (!m) return { x: p[0] };
  return { m, b: sub(p[1], mul(p[0].n > 0n ? inside(m) : m, p[0])) };
}
/** The common point of two different lines; null for parallels. */
export function meet(k: Bent, l: Bent): Point | null {
  if ("x" in k) return "x" in l ? null : [k.x, over(l, k.x)];
  if ("x" in l) return [l.x, over(k, l.x)];
  const d = sub(k.m, l.m);
  if (zero(d)) return null;
  const x = div(sub(l.b, k.b), d);
  const at = x.n <= 0n ? x : div(sub(l.b, k.b), sub(inside(k.m), inside(l.m)));
  return [at, over(k, at)];
}
export const on = (l: Bent, p: Point) => zero("x" in l ? sub(l.x, p[0]) : sub(over(l, p[0]), p[1]));
export const straight = (p: Point, r: Point, x: Q) => add(p[1], mul(div(sub(r[1], p[1]), sub(r[0], p[0])), sub(x, p[0])));

/** Two triangles seen from O = (0, 0), with the glass from x = g on: the corners lie on the lines through O with the slopes 0, 1/2 and −1/3, at fixed places across. */
export function desargues(g: number) {
  const at = (p: Point): Point => [add(p[0], q(g)), p[1]];
  const O: Point = [q(-g), q(0)];
  const from = (d: number, m: Q): Point => {
    const l = { m, b: sub(q(0), mul(-g > 0 ? inside(m) : m, q(-g))) };
    return [q(d - g), over(l, q(d - g))];
  };
  const [A, A2, B, B2, C, C2] = [from(5, q(0)), from(9, q(0)), from(5, q(1, 2)), from(7, q(1, 2)), from(3, q(-1, 3)), from(7, q(-1, 3))];
  const P = meet(line(A, B), line(A2, B2));
  const R2 = meet(line(B, C), line(B2, C2));
  const R = meet(line(C, A), line(C2, A2));
  const all = P && R2 && R ? { P, Q: R2, R } : null;
  const axis = all && line(all.P, all.Q);
  const points = { O, A, A2, B, B2, C, C2, ...(all ?? {}) };
  return {
    closes: all && axis ? on(axis, all.R) : null,
    points: Object.fromEntries(Object.entries(points).map(([k, p]) => [k, at(p)])) as Record<string, Point>,
    /** the path of a line through two of the points, in the places of the drawing */
    path: (l: Bent): [number, number][] => ("x" in l ? [[num(l.x) + g, -99], [num(l.x) + g, 99]] : [-99, 0, 99].map((x) => [x + g, num(over(l, q(x)))])),
    lines: { a: line(O, A), b: line(O, B), c: line(O, C), ab: line(A, B), ab2: line(A2, B2), bc: line(B, C), bc2: line(B2, C2), ca: line(C, A), ca2: line(C2, A2), axis } as Record<string, Bent | null>,
    glassy: Object.values(points).filter((p) => num(p[0]) > 0).length,
  };
}

/* ── Quaternions ──────────────────────────────────────────────────────────────────────────── */

export type H = [number, number, number, number];
export const times = (a: H, b: H): H => [
  a[0] * b[0] - a[1] * b[1] - a[2] * b[2] - a[3] * b[3],
  a[0] * b[1] + a[1] * b[0] + a[2] * b[3] - a[3] * b[2],
  a[0] * b[2] - a[1] * b[3] + a[2] * b[0] + a[3] * b[1],
  a[0] * b[3] + a[1] * b[2] - a[2] * b[1] + a[3] * b[0],
];
export const equal = (a: H, b: H) => a.every((x, i) => x === b[i]);
/** A quaternion as one writes it. */
export function spell(a: H): string {
  const t = a.flatMap((x, i) => (x ? [(x < 0 ? "−" : "+") + (Math.abs(x) === 1 && i ? "" : Math.abs(x)) + ["", "i", "j", "k"][i]] : []));
  return t.length ? t.map((x, i) => (i ? ` ${x[0]} ${x.slice(1)}` : x.replace("+", ""))).join("") : "0";
}
