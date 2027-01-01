import { add, mul, num, q, type Q } from "../nt-whole/field.ts";

export { add, mul, num, q, type Q };
export const sub = (a: Q, b: Q) => q(a.n * b.d - b.n * a.d, a.d * b.d);
/** a : b, for b not 0. */
export const div = (a: Q, b: Q) => q(a.n * b.d, a.d * b.n);
export const same = (a: Q, b: Q) => a.n === b.n && a.d === b.d;
export const zero = (a: Q) => a.n === 0n;
export const [NONE, ONE] = [q(0), q(1)];
const total = (...v: Q[]) => v.reduce(add);
const gcd = (a: bigint, b: bigint): bigint => (b ? gcd(b, a % b) : a < 0n ? -a : a);
/** Numbers in the same ratios without a common divisor, the first of them that is not 0 being positive if `up`. */
export function lowest(v: Q[], up = true): number[] {
  const den = v.reduce((d, x) => (d * x.d) / gcd(d, x.d), 1n);
  const n = v.map((x) => (x.n * den) / x.d);
  const g = n.reduce(gcd, 0n) || 1n;
  const s = up && (n.find((x) => x) ?? 1n) < 0n ? -1n : 1n;
  return n.map((x) => Number((x / g) * s));
}

/* ── A triangle with a point on the line of each side ─────────────────────────────────────── */

/** The ratio in which the point P + t(Q − P) divides PQ, for t other than 1. */
export const ratio = (t: Q) => div(t, sub(ONE, t));
/** D = B + t(C − B), E = C + t(A − C), F = A + t(B − A), none of them a corner. The masses that D and E ask for, the place where F would fit them, and what the three lines do. */
export function ceva(t: [Q, Q, Q]) {
  if (t.some((x) => zero(x) || same(x, ONE))) return null;
  const [l, m, n] = t.map(ratio);
  const product = mul(mul(l, m), n);
  // b = 1, c = λb, a = μc
  const masses = lowest([mul(l, m), ONE, l]);
  const sum = masses[0] + masses[1] + masses[2];
  const ab = masses[0] + masses[1];
  const inside = t.every((x) => x.n > 0n && x.n < x.d);
  const factors = [total(mul(l, m), l, ONE), total(mul(m, n), m, ONE), total(mul(n, l), n, ONE)];
  const over = factors.reduce(mul);
  const gap = sub(product, ONE);
  return {
    ratios: [l, m, n],
    product,
    masses,
    sum,
    /** where on AB, counted from A, a point fits to the masses; null if they add up to 0 */
    fits: ab ? q(masses[1], ab) : null,
    does: same(product, ONE) ? (sum ? "meet" : "parallel") : "miss",
    inside,
    area: inside ? div(mul(gap, gap), over) : null,
    /** the corners of the triangle in the middle, by their masses in A, B, C */
    corners: [
      [mul(l, m), ONE, l],
      [m, mul(m, n), ONE],
      [ONE, n, mul(n, l)],
    ].map((v) => lowest(v)),
  } as const;
}

export type Pt = [number, number];
/** Twice the signed area of PQR: the height of R over the line PQ, up to a factor. */
export const cross = (p: Pt, a: Pt, b: Pt) => (a[0] - p[0]) * (b[1] - p[1]) - (a[1] - p[1]) * (b[0] - p[0]);
/** The heights of the corners over the line through U and V, and the place of D on BC, E on CA, F on AB: null where the line does not meet the side's line in one point. */
export function water(corners: [Pt, Pt, Pt], u: Pt, v: Pt) {
  const h = corners.map((p) => cross(u, v, p));
  const heights = lowest(h.map((x) => q(x)));
  const at = [
    [h[1], h[2]],
    [h[2], h[0]],
    [h[0], h[1]],
  ].map(([p, r]) => (p === r ? null : q(p, p - r)));
  return { h, heights, at, crossed: at.filter((t) => t && t.n > 0n && t.n < t.d).length, corner: h.findIndex((x) => x === 0) };
}

/* ── Affine maps of the plane ─────────────────────────────────────────────────────────────── */

/** x ↦ c + Lx, L by columns. */
export type Affine = { l: [Q, Q]; m: [Q, Q]; c: [Q, Q] };
/** The affine map with (0, 0) ↦ A, (w, 0) ↦ B, (0, h) ↦ C. */
export const through = (a: Pt, b: Pt, c: Pt, w: number, h: number): Affine => ({ l: [q(b[0] - a[0], w), q(b[1] - a[1], w)], m: [q(c[0] - a[0], h), q(c[1] - a[1], h)], c: [q(a[0]), q(a[1])] });
export const apply = (f: Affine, x: Q, y: Q): [Q, Q] => [total(mul(f.l[0], x), mul(f.m[0], y), f.c[0]), total(mul(f.l[1], x), mul(f.m[1], y), f.c[1])];
/** The fixed points: none, one point, a line (a point of it and its direction), or all. */
export function fixed(f: Affine): { kind: "none" | "all" } | { kind: "one"; p: [Q, Q] } | { kind: "line"; p: [Q, Q]; v: [Q, Q] } {
  // (1 − l₀)x − m₀y = c₀ and −l₁x + (1 − m₁)y = c₁
  const rows = [
    [sub(ONE, f.l[0]), sub(NONE, f.m[0]), f.c[0]],
    [sub(NONE, f.l[1]), sub(ONE, f.m[1]), f.c[1]],
  ];
  const det = (i: number, j: number) => sub(mul(rows[0][i], rows[1][j]), mul(rows[0][j], rows[1][i]));
  const d = det(0, 1);
  if (!zero(d)) return { kind: "one", p: [div(det(2, 1), d), div(det(0, 2), d)] };
  if (!zero(det(0, 2)) || !zero(det(1, 2))) return { kind: "none" };
  const r = rows.find((r) => !zero(r[0]) || !zero(r[1]));
  if (!r) return rows.every((r) => zero(r[2])) ? { kind: "all" } : { kind: "none" };
  if (rows.some((r) => zero(r[0]) && zero(r[1]) && !zero(r[2]))) return { kind: "none" };
  return { kind: "line", p: zero(r[0]) ? [NONE, div(r[2], r[1])] : [div(r[2], r[0]), NONE], v: [sub(NONE, r[1]), r[0]] };
}

/* ── Two fences and three strings ─────────────────────────────────────────────────────────── */

/** Posts A, B and A′, B′, and a third post at (1 − t)A + tB in each fence. The three strings, and what they do. */
export function strings(a: Pt, b: Pt, a2: Pt, b2: Pt, t: Q) {
  const s0: Pt = [a2[0] - a[0], a2[1] - a[1]];
  const s1: Pt = [b2[0] - b[0], b2[1] - b[1]];
  const third = [0, 1].map((i) => add(mul(sub(ONE, t), q(s0[i])), mul(t, q(s1[i])))) as [Q, Q];
  const none = [!s0[0] && !s0[1], !s1[0] && !s1[1], zero(third[0]) && zero(third[1])];
  return { strings: [s0.map((x) => q(x)), s1.map((x) => q(x)), third] as [Q, Q][], none, parallel: s0[0] * s1[1] === s0[1] * s1[0], repeated: zero(t) ? 0 : same(t, ONE) ? 1 : null };
}

/* ── The plane with bent lines ────────────────────────────────────────────────────────────── */

/** The slope, on the left of the axis, of the bent line through two points; null for an upright one. To the right of the axis a falling line is twice as steep. */
export function slope(p: [Q, Q], r: [Q, Q]): Q | null {
  const [a, b] = num(p[0]) <= num(r[0]) ? [p, r] : [r, p];
  const dx = sub(b[0], a[0]);
  if (zero(dx)) return null;
  const rise = sub(b[1], a[1]);
  if (rise.n >= 0n) return div(rise, dx);
  const left = a[0].n < 0n ? (b[0].n < 0n ? dx : sub(NONE, a[0])) : NONE;
  const right = b[0].n > 0n ? (a[0].n > 0n ? dx : b[0]) : NONE;
  return div(rise, add(left, mul(q(2), right)));
}
/** Where the bent line through P with the slope m (not 0) has the height y. */
export function reaches(p: [Q, Q], m: Q | null, y: Q): Q {
  if (!m) return p[0];
  if (m.n > 0n) return add(p[0], div(sub(y, p[1]), m));
  // the height over the axis first
  const steep = mul(m, q(2));
  const h = sub(p[1], mul(p[0].n > 0n ? steep : m, p[0]));
  const d = sub(y, h);
  return div(d, d.n < 0n ? steep : m);
}
/** A, B, C on three horizontal lines, A moved to A′ on its own: B′ and C′ by parallels, and whether BC and B′C′ are parallel. */
export function prism(a: Pt, b: Pt, c: Pt, to: number) {
  const [A, B, C] = [a, b, c].map((p) => p.map((x) => q(x)) as [Q, Q]);
  const A2: [Q, Q] = [q(to), A[1]];
  const [ab, ac, bc] = [slope(A, B), slope(A, C), slope(B, C)];
  const B2: [Q, Q] = [reaches(A2, ab, B[1]), B[1]];
  const C2: [Q, Q] = [reaches(A2, ac, C[1]), C[1]];
  const back = slope(B2, C2);
  return { points: [A, B, C], images: [A2, B2, C2], sides: [ab, ac, bc] as const, back, closes: bc && back ? same(bc, back) : bc === back };
}
/** The path of the bent line through P with slope m, over x from −w to w. */
export const bent = (p: [Q, Q], m: Q | null, w: number): Pt[] => {
  const [x, y] = [num(p[0]), num(p[1])];
  if (!m) return [[x, -w], [x, w]];
  const s = num(m);
  const r = s < 0 ? 2 * s : s;
  const h = y - (x > 0 ? r : s) * x;
  return [[-w, h - s * w], [0, h], [w, h + r * w]];
};

/** a + b√2, and where the other automorphism sends it. */
export const pair = (a: number, b: number): Pt => [a + b * Math.SQRT2, a - b * Math.SQRT2];
