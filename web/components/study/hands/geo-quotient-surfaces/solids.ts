/** Finite groups of rotations with a solid that shows them, and the net of lines that belongs to each. */

export type V3 = [number, number, number];
export type Face = { normal: V3; at: V3; corners: V3[] };
export type Poles = { n: number; of: string; one: string; at: V3[] };
export type Solid = { name: string; order: number; faces: Face[]; edges: [V3, V3][]; poles: Poles[] };

const dot = (a: V3, b: V3) => a[0] * b[0] + a[1] * b[1] + a[2] * b[2];
const add = (...all: V3[]) => all.reduce<V3>((s, v) => [s[0] + v[0], s[1] + v[1], s[2] + v[2]], [0, 0, 0]);
const by = (k: number, v: V3): V3 => [k * v[0], k * v[1], k * v[2]];
const cross = (a: V3, b: V3): V3 => [a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0]];
const unit = (v: V3) => by(1 / Math.sqrt(dot(v, v)), v);
const near = (a: number, b: number) => Math.abs(a - b) < 1e-9;
const mean = (all: V3[]) => by(1 / all.length, add(...all));

/** The convex solid with these corners. A face is a plane through three corners that has all others on one side. */
function hull(corners: V3[]) {
  const faces: Face[] = [];
  const k = corners.length;
  for (let a = 0; a < k; a++)
    for (let b = a + 1; b < k; b++)
      for (let c = b + 1; c < k; c++) {
        let normal = unit(cross(add(corners[b], by(-1, corners[a])), add(corners[c], by(-1, corners[a]))));
        if (dot(normal, corners[a]) < 0) normal = by(-1, normal);
        const h = dot(normal, corners[a]);
        if (corners.some((v) => dot(normal, v) > h + 1e-9) || faces.some((f) => near(dot(f.normal, normal), 1))) continue;
        const on = corners.filter((v) => near(dot(normal, v), h));
        const at = mean(on);
        const x = unit(add(on[0], by(-1, at)));
        const y = cross(normal, x);
        const turn = (v: V3) => Math.atan2(dot(add(v, by(-1, at)), y), dot(add(v, by(-1, at)), x));
        faces.push({ normal, at, corners: on.sort((u, v) => turn(u) - turn(v)) });
      }
  const edges: [V3, V3][] = [];
  for (const f of faces)
    f.corners.forEach((u, i) => {
      const v = f.corners[(i + 1) % f.corners.length];
      if (!edges.some(([p, q]) => (p === u && q === v) || (p === v && q === u))) edges.push([u, v]);
    });
  return { faces, edges };
}

const signs = [1, -1];
const EDGES = ["middles of edges", "the middle of an edge"] as const;
const CORNERS = ["corners", "a corner"] as const;
const FACES = ["middles of faces", "the middle of a face"] as const;
const poles = (n: number, [of, one]: readonly [string, string], at: V3[]): Poles => ({ n, of, one, at });

function regular(name: string, order: number, corners: V3[], ofCorner: number, ofFace: number): Solid {
  const { faces, edges } = hull(corners.map(unit));
  const c = poles(ofCorner, CORNERS, corners.map(unit));
  const f = poles(ofFace, FACES, faces.map((x) => x.at));
  const e = poles(2, EDGES, edges.map(([u, v]) => mean([u, v])));
  return { name, order, faces, edges, poles: ofCorner <= ofFace ? [e, c, f] : [e, f, c] };
}

const ring = (n: number, z: number, r = 1): V3[] => Array.from({ length: n }, (_, i) => [r * Math.cos((2 * Math.PI * i) / n), r * Math.sin((2 * Math.PI * i) / n), z]);

/** A flat polygon with n corners, as thick as cardboard. */
export function polygon(n: number): Solid {
  const h = 0.09;
  const up = ring(n, h);
  const { faces, edges } = hull([...up, ...ring(n, -h)]);
  const rim = ring(n, 0);
  return {
    name: "Flat polygon",
    order: 2 * n,
    faces,
    edges,
    poles: [poles(2, CORNERS, rim), poles(2, ["middles of sides", "the middle of a side"], rim.map((v, i) => mean([v, rim[(i + 1) % n]]))), poles(n, FACES, [[0, 0, h], [0, 0, -h]])],
  };
}

/** A pyramid. Only the turns about its axis carry it to itself (for a floor with three corners the sides are longer than the floor). */
export function pyramid(n: number): Solid {
  const z = 0.45;
  const { faces, edges } = hull([[0, 0, 1], ...ring(n, -z, 0.8)]);
  return { name: "Pyramid", order: n, faces, edges, poles: [poles(n, ["the top", "the top"], [[0, 0, 1]]), poles(n, ["the middle of the floor", "the middle of the floor"], [[0, 0, -z]])] };
}

const g = (1 + Math.sqrt(5)) / 2;
const TETRAHEDRON = regular("Tetrahedron", 12, [[1, 1, 1], [1, -1, -1], [-1, 1, -1], [-1, -1, 1]], 3, 3);
const CUBE = regular("Cube", 24, signs.flatMap((x) => signs.flatMap((y) => signs.map((z): V3 => [x, y, z]))), 3, 4);
const ICOSAHEDRON = regular("Icosahedron", 60, signs.flatMap((x) => signs.flatMap((y): V3[] => [[0, x, y * g], [x, y * g, 0], [y * g, 0, x]])), 5, 3);

export const NAMES = ["Tetrahedron", "Cube", "Icosahedron", "Flat polygon", "Pyramid"];
export const solid = (which: number, n: number) => (which < 3 ? [TETRAHEDRON, CUBE, ICOSAHEDRON][which] : which === 3 ? polygon(n) : pyramid(n));

/** A knot of the net: the line m of the arm j, counted from the end, or the middle line, which stands at the place n of every arm. */
export type Knot = { arm: number; m: number };
export const MIDDLE: Knot = { arm: -1, m: 0 };

/** All lines: the middle one, then the arms from the end to the middle. */
export const knots = (s: Solid): Knot[] => [MIDDLE, ...s.poles.flatMap((p, arm) => Array.from({ length: p.n - 1 }, (_, i) => ({ arm, m: i + 1 })))];

export const beside = (s: Solid, k: Knot): Knot[] =>
  k.arm < 0 ? s.poles.flatMap((p, arm) => (p.n > 1 ? [{ arm, m: p.n - 1 }] : [])) : [...(k.m > 1 ? [{ arm: k.arm, m: k.m - 1 }] : []), k.m < s.poles[k.arm].n - 1 ? { arm: k.arm, m: k.m + 1 } : MIDDLE];

/** The degree of the form that is zero at the poles of one orbit. */
export const degree = (s: Solid, j: number) => s.order / s.poles[j].n;
export const total = (s: Solid, e: number[]) => e.reduce((d, x, j) => d + x * degree(s, j), 0);

/** Does the product of the forms with these exponents stay the same under all matrices of the group? Tested at one pole of each orbit. */
export const invariant = (s: Solid, e: number[]) => s.poles.every((p, j) => Number.isInteger(((total(s, e) - 2 * e[j]) / p.n) / 2));

/** The order of the product along a line: from the exponent at the end of the arm in equal steps to half the degree in the middle. */
export const along = (s: Solid, e: number[], k: Knot) => (k.arm < 0 ? total(s, e) / 2 : e[k.arm] + (k.m * (total(s, e) - 2 * e[k.arm])) / (2 * s.poles[k.arm].n));

/** How often the curve on which the product is zero meets a line. */
export const contacts = (s: Solid, e: number[], k: Knot) => 2 * along(s, e, k) - beside(s, k).reduce((v, x) => v + along(s, e, x), 0);

/** Does one more knot of weight 1, joined where the curve meets the lines, make a balanced net? */
export function balances(s: Solid, e: number[]) {
  const met = knots(s).filter((k) => contacts(s, e, k));
  return met.reduce((v, k) => v + contacts(s, e, k) * along(s, e, k), 0) === 2;
}
