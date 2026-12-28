export type Pt = [number, number];
export const cross = (p: Pt, a: Pt, b: Pt) => (a[0] - p[0]) * (b[1] - p[1]) - (a[1] - p[1]) * (b[0] - p[0]);
const eq = (a: Pt, b: Pt) => a[0] === b[0] && a[1] === b[1];

/** The corners of the convex hull, against the clock; two points for a segment, one for a point. */
export function hull(points: Pt[]): Pt[] {
  const p = [...points].sort((a, b) => a[0] - b[0] || a[1] - b[1]).filter((x, i, v) => !i || !eq(x, v[i - 1]));
  if (p.length < 3) return p;
  const half = (v: Pt[]) => {
    const out: Pt[] = [];
    for (const x of v) {
      while (out.length > 1 && cross(out[out.length - 2], out[out.length - 1], x) <= 0) out.pop();
      out.push(x);
    }
    return out.slice(0, -1);
  };
  const [low, high] = [half(p), half([...p].reverse())];
  return [...low, ...high];
}

/** Points of the hull's corners with positive weights (numerators over one denominator) that give x, at most three; or an edge with x strictly on the other side; null for neither (all points on one line, x beside it). */
export function between(points: Pt[], x: Pt): { from: Pt[]; weights: number[]; of: number } | { edge: [Pt, Pt] } | null {
  const h = hull(points);
  if (h.length === 1) return eq(h[0], x) ? { from: h, weights: [1], of: 1 } : null;
  if (h.length === 2) {
    const [a, b] = h;
    if (cross(a, b, x)) return null;
    const i = a[0] === b[0] ? 1 : 0;
    const [s, t, of] = [b[i] - x[i], x[i] - a[i], b[i] - a[i]];
    return s >= 0 && t >= 0 ? pack([a, b], [s, t], of) : null;
  }
  const out = h.findIndex((a, i) => cross(a, h[(i + 1) % h.length], x) < 0);
  if (out >= 0) return { edge: [h[out], h[(out + 1) % h.length]] };
  for (let i = 1; i + 1 < h.length; i++) {
    const t = [h[0], h[i], h[i + 1]];
    const w = [cross(t[1], t[2], x), cross(t[2], t[0], x), cross(t[0], t[1], x)];
    if (w.every((v) => v >= 0)) return pack(t, w, cross(t[0], t[1], t[2]));
  }
  throw new Error("inside, but in no triangle");
}
const gcd = (a: number, b: number): number => (b ? gcd(b, a % b) : a);
function pack(from: Pt[], weights: number[], of: number) {
  const keep = weights.map((w, i) => i).filter((i) => weights[i]);
  const g = keep.reduce((g, i) => gcd(g, weights[i]), of);
  return { from: keep.map((i) => from[i]), weights: keep.map((i) => weights[i] / g), of: of / g };
}

/** The side of each place of a closed path (1, −1, or 0 in the river), and the runs that cross. */
export function runs(path: Pt[], f: (p: Pt) => number) {
  const signs = path.map((p) => Math.sign(f(p)));
  return { signs, crossed: signs.map((s, i) => s * signs[(i + 1) % signs.length] < 0) };
}

/** The weights of P with respect to a triangle, as numerators over `of` > 0. */
export function weights([a, b, c]: Pt[], p: Pt) {
  const of = cross(a, b, c);
  const w = [cross(b, c, p), cross(c, a, p), cross(a, b, p)];
  return of < 0 ? { w: w.map((x) => -x), of: -of } : { w, of };
}

/** All differences b − a of corners, and the hull of all differences of two polygons. */
export const differences = (a: Pt[], b: Pt[]) => a.flatMap((p) => b.map((r): Pt => [r[0] - p[0], r[1] - p[1]]));
/** The point of a convex polygon (by its corners, against the clock) that is nearest to 0, and where 0 lies. */
export function nearest(h: Pt[]): { zero: "outside" | "border" | "inside"; p: Pt; edge: [Pt, Pt] | null } {
  if (h.length === 1) return { zero: h[0][0] || h[0][1] ? "outside" : "border", p: h[0], edge: null };
  let best = { d: Infinity, p: h[0], edge: null as [Pt, Pt] | null };
  h.forEach((a, i) => {
    const b = h[(i + 1) % h.length];
    const v: Pt = [b[0] - a[0], b[1] - a[1]];
    const t = Math.min(1, Math.max(0, -(a[0] * v[0] + a[1] * v[1]) / (v[0] ** 2 + v[1] ** 2)));
    const p: Pt = [a[0] + t * v[0], a[1] + t * v[1]];
    const d = p[0] ** 2 + p[1] ** 2;
    if (d < best.d - 1e-12) best = { d, p, edge: [a, b] };
  });
  const turns = h.map((a, i) => cross(a, h[(i + 1) % h.length], [0, 0]));
  const zero = best.d < 1e-12 ? "border" : h.length > 2 && turns.every((t) => t > 0) ? "inside" : "outside";
  return { zero, p: best.p, edge: best.edge };
}
/** Whether a point is in a polygon, its border included. */
export function inPolygon(poly: Pt[], x: Pt) {
  let odd = false;
  for (let i = 0; i < poly.length; i++) {
    const [a, b] = [poly[i], poly[(i + 1) % poly.length]];
    if (!cross(a, b, x) && (x[0] - a[0]) * (x[0] - b[0]) <= 0 && (x[1] - a[1]) * (x[1] - b[1]) <= 0) return true;
    if (a[1] > x[1] !== b[1] > x[1] && x[0] < a[0] + ((x[1] - a[1]) * (b[0] - a[0])) / (b[1] - a[1])) odd = !odd;
  }
  return odd;
}
