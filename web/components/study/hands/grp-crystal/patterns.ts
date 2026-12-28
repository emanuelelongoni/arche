/** Plane patterns in the coordinates of a basis of their shifts. Lengths along the basis are counted in twelfths, so all centres and mirrors have whole numbers. */
export type Pair = [number, number];
export type Matrix = [Pair, Pair]; // rows
export type Motion = { A: Matrix; t: Pair };
export type Shape = "rectangle" | "rhombus" | "square" | "triangles";
/** The part of a motion that turns the plane over: a reflection along the first shift, or across it (only for a net of triangles are these two cases different). */
export type Over = "none" | "along" | "across";
export interface Choice {
  turns: 1 | 2 | 3 | 4 | 6;
  shape: Shape;
  over: Over;
  /** Where the motion that turns the plane over sends the origin. */
  x: Pair;
}

export const U = 12;
const mod = (v: number) => ((v % U) + U) % U;
const wrap = (p: Pair): Pair => [mod(p[0]), mod(p[1])];
const apply = (A: Matrix, p: Pair): Pair => [A[0][0] * p[0] + A[0][1] * p[1], A[1][0] * p[0] + A[1][1] * p[1]];
const times = (A: Matrix, B: Matrix): Matrix => {
  const [c, d] = [apply(A, [B[0][0], B[1][0]]), apply(A, [B[0][1], B[1][1]])];
  return [
    [c[0], d[0]],
    [c[1], d[1]],
  ];
};
const key = (p: Pair) => p.join();
export const det = (A: Matrix) => A[0][0] * A[1][1] - A[0][1] * A[1][0];
export const send = (g: Motion, p: Pair): Pair => {
  const [u, v] = apply(g.A, p);
  return [u + g.t[0], v + g.t[1]];
};

const ONE: Matrix = [[1, 0], [0, 1]];
const minus = (A: Matrix): Matrix => [[-A[0][0], -A[0][1]], [-A[1][0], -A[1][1]]];
/** The turn by a full turn divided by the number, in the basis of the shifts. */
const TURN: Record<Choice["turns"], Matrix> = { 1: ONE, 2: minus(ONE), 3: [[0, -1], [1, -1]], 4: [[0, -1], [1, 0]], 6: [[1, -1], [1, 0]] };
const FLIP: Record<Shape, Matrix> = {
  rectangle: [[1, 0], [0, -1]],
  square: [[1, 0], [0, -1]],
  rhombus: [[0, 1], [1, 0]],
  triangles: [[1, -1], [0, -1]],
};
/** The basis of the shifts in the plane, y upwards. */
export const BASIS: Record<Shape, [Pair, Pair]> = {
  rectangle: [[1.24, 0], [0, 0.86]],
  rhombus: [[0.72, 0.5], [0.72, -0.5]],
  square: [[1, 0], [0, 1]],
  triangles: [[1, 0], [-0.5, Math.sqrt(3) / 2]],
};
export const at = (shape: Shape, p: Pair): Pair => {
  const [a, b] = BASIS[shape];
  return [(p[0] * a[0] + p[1] * b[0]) / U, (p[0] * a[1] + p[1] * b[1]) / U];
};
export const flip = (c: Choice): Matrix => (c.over === "across" ? minus(FLIP[c.shape]) : FLIP[c.shape]);

/** The places where the motion that turns over may send a centre of the highest order: the other centres of this order, up to shifts. */
export function places(turns: Choice["turns"], shape: Shape): Pair[] {
  if (turns === 1) return shape === "rectangle" ? [[0, 0], [6, 0]] : [[0, 0]];
  if (turns === 2) return [[0, 0], [6, 0], [0, 6], [6, 6]];
  if (turns === 3) return [[0, 0], [8, 4], [4, 8]];
  return turns === 4 ? [[0, 0], [6, 6]] : [[0, 0]];
}

/** All motions up to shifts, or a shift that would have to be added to the given ones. */
export function motions(c: Choice): { all: Motion[]; extra: Pair | null } {
  const some: Motion[] = [{ A: TURN[c.turns], t: [0, 0] }];
  if (c.over !== "none") some.push({ A: flip(c), t: wrap(c.x) });
  const found = new Map<string, Motion>([[key(ONE[0]) + key(ONE[1]), { A: ONE, t: [0, 0] }]]);
  const todo = [...found.values()];
  while (todo.length) {
    const g = todo.pop()!;
    for (const h of some) {
      const f: Motion = { A: times(g.A, h.A), t: wrap(send(g, h.t)) };
      const k = key(f.A[0]) + key(f.A[1]);
      const old = found.get(k);
      if (!old) {
        found.set(k, f);
        todo.push(f);
      } else if (key(old.t) !== key(f.t)) return { all: [], extra: wrap([f.t[0] - old.t[0], f.t[1] - old.t[1]]) };
    }
  }
  return { all: [...found.values()], extra: null };
}

export interface Marks {
  /** The orders of the centres that lie on no mirror, and of those on mirrors, one from each orbit. */
  free: number[];
  corners: number[];
  borders: number;
}

const STEPS: Pair[] = [-1, 0, 1].flatMap((a) => [-1, 0, 1].map((b): Pair => [a, b])).filter(([a, b]) => a || b);
export function marks(all: Motion[]): Marks {
  const grid = Array.from({ length: U * U }, (_, i): Pair => [i % U, Math.floor(i / U)]);
  const fixes = (g: Motion, p: Pair) => key(wrap(send(g, p))) === key(p);
  const seen = new Set<string>();
  const [free, corners]: number[][] = [[], []];
  for (const p of grid) {
    const stay = all.filter((g) => fixes(g, p));
    const turns = stay.filter((g) => det(g.A) === 1).length;
    if (turns === 1 || seen.has(key(p))) continue;
    all.forEach((g) => seen.add(key(wrap(send(g, p)))));
    (stay.length > turns ? corners : free).push(turns);
  }
  // Points on mirrors, joined along the mirrors and by the motions.
  const up = new Map(grid.filter((p) => all.some((g) => det(g.A) === -1 && fixes(g, p))).map((p) => [key(p), key(p)]));
  const root = (k: string): string => (up.get(k) === k ? k : root(up.get(k)!));
  const join = (p: Pair, q: Pair) => up.set(root(key(wrap(p))), root(key(wrap(q))));
  for (const k of [...up.keys()]) {
    const p = k.split(",").map(Number) as Pair;
    for (const g of all) {
      join(p, send(g, p));
      if (det(g.A) === -1 && fixes(g, p)) STEPS.filter((d) => key(apply(g.A, d)) === key(d)).forEach((d) => join(p, [p[0] + d[0], p[1] + d[1]]));
    }
  }
  const down = (a: number, b: number) => b - a;
  return { free: free.sort(down), corners: corners.sort(down), borders: new Set([...up.keys()].map(root)).size };
}

/** The seventeen kinds, by free centres; corners; borders. Only p1 and pg agree in all three. */
export const NAMES: Record<string, string> = {
  ";;0": "p1",
  "2,2,2,2;;0": "p2",
  "3,3,3;;0": "p3",
  "4,4,2;;0": "p4",
  "6,3,2;;0": "p6",
  ";;2": "pm",
  ";;1": "cm",
  ";2,2,2,2;1": "pmm",
  "2,2;;1": "pmg",
  "2,2;;0": "pgg",
  "2;2,2;1": "cmm",
  ";3,3,3;1": "p3m1",
  "3;3;1": "p31m",
  ";4,4,2;1": "p4m",
  "4;2;1": "p4g",
  ";6,3,2;1": "p6m",
};
export const name = (all: Motion[]) => {
  const m = marks(all);
  const k = `${m.free};${m.corners};${m.borders}`;
  return k === ";;0" && all.length === 2 ? "pg" : NAMES[k];
};

/** The lines of a pattern near the origin: through a point, in a direction, as a mirror or as the axis of a glide. */
export function axes(c: Choice, all: Motion[], reach = 4): { p: Pair; d: Pair; mirror: boolean }[] {
  const lines = new Map<string, { p: Pair; d: Pair; mirror: boolean }>();
  for (const g of all.filter((m) => det(m.A) === -1)) {
    const d2 = STEPS.map((s): Pair => [s[0] + apply(g.A, s)[0], s[1] + apply(g.A, s)[1]]).find(([a, b]) => a || b)!;
    const e = at(c.shape, d2);
    const l = Math.hypot(...e);
    const d: Pair = e[0] < -1e-9 || (Math.abs(e[0]) < 1e-9 && e[1] < 0) ? [-e[0] / l, -e[1] / l] : [e[0] / l, e[1] / l];
    for (let i = -reach; i <= reach; i++)
      for (let j = -reach; j <= reach; j++) {
        const v = at(c.shape, [g.t[0] + i * U, g.t[1] + j * U]);
        const along = v[0] * d[0] + v[1] * d[1];
        const p: Pair = [(v[0] - along * d[0]) / 2, (v[1] - along * d[1]) / 2];
        const k = [...d, ...p].map((n) => Math.round(n * 1000) + 0).join();
        const mirror = Math.abs(along) < 1e-9;
        if (mirror || !lines.has(k)) lines.set(k, { p, d, mirror });
      }
  }
  return [...lines.values()];
}
