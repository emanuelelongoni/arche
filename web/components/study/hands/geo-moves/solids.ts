export type P3 = [number, number, number];
/** q regular polygons with p corners round one point: what is missing to a full turn, in degrees times p, and how large a solid would be. */
export function room(p: number, k: number) {
  const gap = 360 - (k * 180 * (p - 2)) / p;
  const d = 2 * p + 2 * k - p * k;
  const kind = d > 0 ? ("gap" as const) : d === 0 ? ("floor" as const) : ("too much" as const);
  return { angle: 180 - 360 / p, gap, kind, corners: d > 0 ? (4 * p) / d : 0, edges: d > 0 ? (2 * p * k) / d : 0, faces: d > 0 ? (4 * k) / d : 0 };
}

export const minus = (a: P3, b: P3): P3 => [a[0] - b[0], a[1] - b[1], a[2] - b[2]];
export const dot = (a: P3, b: P3) => a[0] * b[0] + a[1] * b[1] + a[2] * b[2];
const by = (a: P3, b: P3): P3 => [a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0]];
const mean = (v: P3[]): P3 => [0, 1, 2].map((i) => v.reduce((s, x) => s + x[i], 0) / v.length) as P3;
const unit = (a: P3): P3 => a.map((x) => x / Math.sqrt(dot(a, a))) as P3;
export type Solid = { corners: P3[]; edges: [number, number][]; faces: number[][] };
/** The solid of a set of corners all of whose edges have the least distance; each face goes round. */
export function solid(corners: P3[]): Solid {
  const far = (i: number, j: number) => Math.sqrt(dot(minus(corners[i], corners[j]), minus(corners[i], corners[j])));
  const n = corners.length;
  let least = Infinity;
  for (let i = 0; i < n; i++) for (let j = 0; j < i; j++) least = Math.min(least, far(i, j));
  const edges: [number, number][] = [];
  for (let i = 0; i < n; i++) for (let j = 0; j < i; j++) if (far(i, j) < least + 1e-6) edges.push([j, i]);
  const next = corners.map((_, i) => edges.flatMap(([a, b]) => (a === i ? [b] : b === i ? [a] : [])));
  const faces = new Map<string, number[]>();
  for (let i = 0; i < n; i++)
    for (const j of next[i])
      for (const k of next[i]) {
        if (j === k) continue;
        const w = by(minus(corners[j], corners[i]), minus(corners[k], corners[i]));
        const h = dot(w, corners[i]);
        if (h <= 0 || corners.some((c) => dot(w, c) > h + 1e-6)) continue;
        const on = corners.flatMap((c, m) => (Math.abs(dot(w, c) - h) < 1e-6 ? [m] : []));
        const key = on.join();
        if (faces.has(key)) continue;
        const o = mean(on.map((m) => corners[m]));
        const e = unit(minus(corners[on[0]], o));
        const f = by(unit(w), e);
        const at = (m: number) => Math.atan2(dot(minus(corners[m], o), f), dot(minus(corners[m], o), e));
        faces.set(key, on.sort((a, b) => at(a) - at(b)));
      }
  return { corners, edges, faces: [...faces.values()] };
}
const PM = [1, -1];
const G = (1 + Math.sqrt(5)) / 2;
const CUBE = PM.flatMap((x) => PM.flatMap((y) => PM.map((z): P3 => [x, y, z])));
export const middles = (s: Solid): P3[] => s.faces.map((f) => mean(f.map((i) => s.corners[i])));
const TWENTY = solid(PM.flatMap((s) => PM.flatMap((t): P3[] => [[0, s, t * G], [s, t * G, 0], [t * G, 0, s]])));
/** Every solid in the ball with the radius 1. */
const ball = (s: Solid): Solid => ({ ...s, corners: s.corners.map(unit) });
export const SOLIDS: { name: string; p: number; q: number; solid: Solid }[] = [
  { name: "tetrahedron", p: 3, q: 3, solid: ball(solid(CUBE.filter((c) => c[0] * c[1] * c[2] === 1))) },
  { name: "cube", p: 4, q: 3, solid: ball(solid(CUBE)) },
  { name: "octahedron", p: 3, q: 4, solid: ball(solid(middles(solid(CUBE)))) },
  { name: "icosahedron", p: 3, q: 5, solid: ball(TWENTY) },
  { name: "dodecahedron", p: 5, q: 3, solid: ball(solid(middles(TWENTY))) },
];
/** The turn by so many degrees about an axis. */
export function turned(x: P3, axis: P3, degrees: number): P3 {
  const a = unit(axis);
  const t = (degrees * Math.PI) / 180;
  const c = Math.cos(t);
  const w = by(a, x);
  const d = dot(a, x) * (1 - c);
  return [0, 1, 2].map((i) => c * x[i] + Math.sin(t) * w[i] + d * a[i]) as P3;
}
/** Is the solid sent to itself? */
export const kept = (s: Solid, axis: P3, degrees: number) =>
  s.corners.every((c) => {
    const x = turned(c, axis, degrees);
    return s.corners.some((y) => dot(minus(x, y), minus(x, y)) < 1e-9);
  });
/** An end of an axis over a corner, the middle of an edge or the middle of a face; how many places of this sort there are, and how many turns leave each alone. */
export function poles(i: number, over: "corner" | "edge" | "face") {
  const { p, q, solid: s } = SOLIDS[i];
  const of = over === "corner" ? s.corners : over === "face" ? middles(s) : s.edges.map((e) => mean(e.map((c) => s.corners[c])));
  return { axis: unit(of[0]), many: of.length, order: over === "corner" ? q : over === "face" ? p : 2 };
}
