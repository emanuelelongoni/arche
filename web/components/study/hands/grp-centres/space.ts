/** Rotations of space as quaternions of length 1, the finite groups that they generate, and the poles of such a group. */
export type Quat = [number, number, number, number];
export type Vec = [number, number, number];

export const mul = ([a, b, c, d]: Quat, [e, f, g, h]: Quat): Quat => [a * e - b * f - c * g - d * h, a * f + b * e + c * h - d * g, a * g - b * h + c * e + d * f, a * h + b * g - c * f + d * e];
const size = (v: number[]) => Math.hypot(...v);
export const unit = (v: Vec): Vec => v.map((x) => x / size(v)) as Vec;
/** The quaternion of the turn by an angle in degrees about an axis. */
export const turn = (axis: Vec, degrees: number): Quat => {
  const t = (degrees * Math.PI) / 360;
  const u = unit(axis);
  return [Math.cos(t), ...(u.map((x) => Math.sin(t) * x) as Vec)];
};
/** v goes to q v q⁻¹. */
export const act = (q: Quat, v: Vec): Vec => mul(mul(q, [0, ...v]), [q[0], -q[1], -q[2], -q[3]]).slice(1) as Vec;
/** The axis and the angle from 0 to 180 degrees. The identity has no axis. */
export const read = (q: Quat): { axis: Vec | null; angle: number } => {
  const s = q[0] < -1e-9 ? -1 : 1;
  const v = q.slice(1).map((x) => s * x) as Vec;
  const n = size(v);
  return { axis: n < 1e-9 ? null : unit(v), angle: (2 * Math.atan2(n, s * q[0]) * 180) / Math.PI };
};

const near = (a: number[], b: number[]) => a.every((x, i) => Math.abs(x - b[i]) < 1e-6);
const same = (p: Quat, q: Quat) => near(p, q) || near(p, q.map((x) => -x));

/** All rotations that the given ones generate, one quaternion for each. */
export function group(...gens: Quat[]): Quat[] {
  const all: Quat[] = [[1, 0, 0, 0]];
  for (let i = 0; i < all.length; i++)
    for (const g of gens) {
      const h = mul(g, all[i]);
      if (!all.some((x) => same(x, h))) all.push(h);
    }
  return all;
}

/** The kinds of poles: the points of each kind, and how many elements leave such a point alone, with the identity. */
export function poles(g: Quat[]): { at: Vec[]; order: number }[] {
  const pts: Vec[] = [];
  for (const q of g) {
    const { axis, angle } = read(q);
    if (axis && angle > 1e-6) for (const p of [axis, axis.map((x) => -x) as Vec]) if (!pts.some((x) => near(x, p))) pts.push(p);
  }
  const kinds: { at: Vec[]; order: number }[] = [];
  for (const p of pts) {
    if (kinds.some((k) => k.at.some((x) => near(x, p)))) continue;
    const at: Vec[] = [];
    for (const q of g) {
      const r = act(q, p);
      if (!at.some((x) => near(x, r))) at.push(r);
    }
    kinds.push({ at, order: g.length / at.length });
  }
  return kinds.sort((a, b) => b.order - a.order || a.at.length - b.at.length);
}

const Z: Vec = [0, 0, 1];
const D: Vec = [1, 1, 1];
const PHI = (1 + Math.sqrt(5)) / 2;
const signs = [1, -1];
const round = (n: number, z: number, r = 1): Vec[] => Array.from({ length: n }, (_, i) => [r * Math.cos((2 * Math.PI * i) / n), r * Math.sin((2 * Math.PI * i) / n), z]);
const cube = signs.flatMap((x) => signs.flatMap((y) => signs.map((z): Vec => [x, y, z])));
const ico = signs.flatMap((s) => signs.flatMap((t): Vec[] => [[0, s, t * PHI], [s, t * PHI, 0], [t * PHI, 0, s]]));
/** The pairs of corners at the least distance. */
const edges = (c: Vec[]) => {
  const all = c.flatMap((p, i) => c.slice(i + 1).map((q, j) => [i, i + 1 + j, size(p.map((x, k) => x - q[k]))]));
  const m = Math.min(...all.map((e) => e[2]));
  return all.filter((e) => e[2] < m + 1e-6).map(([i, j]) => [i, j]);
};
const ring = (n: number, from = 0) => Array.from({ length: n }, (_, i) => [from + i, from + ((i + 1) % n)]);
const posts = (n: number) => Array.from({ length: n }, (_, i) => [i, n + i]);

export type Solid = { name: string; turns: Quat[]; corners: Vec[]; edges: number[][] };
export const SOLIDS: Solid[] = [
  { name: "Cube", turns: group(turn(Z, 90), turn(D, 120)), corners: cube, edges: edges(cube) },
  { name: "Brick", turns: group(turn(Z, 180), turn([1, 0, 0], 180)), corners: cube.map(([x, y, z]) => [1.5 * x, y, 0.65 * z]), edges: edges(cube) },
  { name: "Pyramid over a square", turns: group(turn(Z, 90)), corners: [...round(4, -0.5), [0, 0, 1.1]], edges: [...ring(4), ...[0, 1, 2, 3].map((i) => [i, 4])] },
  { name: "Prism over a triangle", turns: group(turn(Z, 120), turn([1, 0, 0], 180)), corners: [...round(3, 0.6), ...round(3, -0.6)], edges: [...ring(3), ...ring(3, 3), ...posts(3)] },
  { name: "Icosahedron", turns: group(turn([0, 1, PHI], 72), turn(D, 120)), corners: ico, edges: edges(ico) },
];

/** From space to the sheet: turned about the upright axis, seen a little from above. The third number says how near a point is. */
export const view = ([x, y, z]: Vec, degrees: number, tilt = 0.38): Vec => {
  const a = (degrees * Math.PI) / 180;
  const [u, v] = [x * Math.cos(a) - y * Math.sin(a), x * Math.sin(a) + y * Math.cos(a)];
  return [u, z * Math.cos(tilt) + v * Math.sin(tilt), -v * Math.cos(tilt) + z * Math.sin(tilt)];
};
