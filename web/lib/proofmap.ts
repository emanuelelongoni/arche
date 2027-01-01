// The picture of how the proofs of one statement hang together: rooms joined by struts, grown into
// one body as a printed bracket is, the common ground at the foot and the statement at the top.
// A YAML file names the rooms and the struts; the body is computed from them, once wide and once
// for a phone, when the site is built.
import { inline } from "./render";

interface Room {
  text: string;
  /** A figure that stands above the text. */
  figure?: string;
  /** Centre and size as [x, y, width, height]: x and width in hundredths of the width, y and height in pixels. */
  wide: [number, number, number, number];
  narrow: [number, number, number, number];
  tone?: "goal" | "shared" | "ground";
}
export interface ProofMapSpec {
  alt: string;
  caption?: string;
  height: { wide: number; narrow: number };
  /** Where the ground runs. What lies under it is common to the proofs. */
  ground: { wide: number; narrow: number };
  rooms: Record<string, Room>;
  /** [from, to, thickness, bend]: the bend is sideways, in pixels, one for both sizes or [wide, narrow]. */
  struts: [string, string, number?, (number | [number, number])?][];
  /** Names for the routes, placed as rooms are. */
  routes?: { text: string; wide: [number, number]; narrow: [number, number] }[];
}
export interface ProofMapView {
  alt: string;
  caption: string;
  sizes: {
    name: "wide" | "narrow";
    width: number;
    height: number;
    ground: number;
    body: string;
    lines: string[];
    rooms: { left: number; top: number; width: number; height: number; tone: string; html: string }[];
    routes: { left: number; top: number; html: string }[];
  }[];
}

type P = [number, number];
/** How square a room is: 2 is an ellipse. */
const SQUARE = 2.7;
const WIDTH = { wide: 760, narrow: 344 };
const STEP = 2;

/** Union with a fillet of about k. */
const blend = (a: number, b: number, k: number) => {
  const h = Math.max(k - Math.abs(a - b), 0) / k;
  return Math.min(a, b) - (h * h * h * k) / 6;
};

const g = globalThis as typeof globalThis & { __archeMaps?: Map<string, ProofMapView> };

/** Computed once for each description, and kept. */
export function proofMap(spec: ProofMapSpec, figure: (name: string, caption?: string) => string | null): ProofMapView {
  g.__archeMaps ??= new Map();
  const key = JSON.stringify(spec);
  const view = g.__archeMaps.get(key) ?? compute(spec, figure);
  g.__archeMaps.set(key, view);
  return view;
}

function compute(spec: ProofMapSpec, figure: (name: string, caption?: string) => string | null): ProofMapView {
  return { alt: spec.alt, caption: spec.caption ? inline(spec.caption) : "", sizes: [grow(spec, "wide", figure), grow(spec, "narrow", figure)] };
}

function grow(spec: ProofMapSpec, name: "wide" | "narrow", figure: (name: string, caption?: string) => string | null): ProofMapView["sizes"][number] {
  const W = WIDTH[name];
  const H = spec.height[name];
  const thin = name === "wide" ? 1 : 0.62;
  const fillet = name === "wide" ? 46 : 26;
  const rooms = Object.fromEntries(
    Object.entries(spec.rooms).map(([id, r]) => {
      const [x, y, w, h] = r[name];
      return [id, { x: (x * W) / 100, y, w: (w * W) / 100, h, tone: r.tone ?? "", html: (r.figure ? (figure(r.figure, r.text) ?? "") : "") + inline(r.text) }];
    }),
  );
  const struts = spec.struts.map(([a, b, t = 11, bends = 0]) => {
    const bend = Array.isArray(bends) ? bends[name === "wide" ? 0 : 1] : bends;
    const p = rooms[a];
    const q = rooms[b];
    if (!p || !q) throw new Error(`proof map: a strut joins ${a} and ${b}, and one of them is not a room`);
    const mid: P = [(p.x + q.x) / 2 + bend * thin, (p.y + q.y) / 2];
    return Array.from({ length: 19 }, (_, i): [number, number, number] => {
      const s = i / 18;
      const u = 1 - s;
      // A strut is slender in the middle and spreads into what it holds.
      const r = t * thin * (0.62 + 1.1 * (2 * s - 1) ** 4);
      return [u * u * p.x + 2 * u * s * mid[0] + s * s * q.x, u * u * p.y + 2 * u * s * mid[1] + s * s * q.y, r];
    });
  });
  const ground = spec.ground[name];
  // Roots: they leave the lowest rooms, wander down and come to a point.
  const roots = Object.values(rooms)
    .filter((q) => q.y > ground)
    .flatMap((r) =>
      [-0.86, -0.6, -0.38, -0.12, 0.13, 0.4, 0.66, 0.88].map((u, i) => {
        const x = r.x + (u * r.w) / 2;
        const y = r.y + (r.h / 2) * (1 - Math.abs(u) ** SQUARE) ** (1 / SQUARE) - 4;
        const long = [58, 88, 62, 96, 74, 92, 66, 54][i] * (name === "wide" ? 1 : 0.8);
        const lean = Math.max(10 - x, Math.min(W - 10 - x, u * 92 * thin));
        return Array.from({ length: 19 }, (_, k): [number, number, number] => {
          const t = k / 18;
          return [x + lean * t ** 1.4 + Math.sin(t * 5.2 + i * 2.1) * 5 * t, y + long * t, (i % 2 ? 6 : 4.4) * thin * (1 - t) ** 0.9 + 1.5];
        });
      }),
    );
  // With the box round each: a point too far from it is not measured, since a page of an atom computes this while its reader waits.
  const all = [...struts.map((s) => ({ s, k: fillet })), ...roots.map((s) => ({ s, k: 15 }))].map(({ s, k }) => {
    const wide = Math.max(...s.map((q) => q[2])) + 2 * fillet;
    const [xs, ys] = [s.map((q) => q[0]), s.map((q) => q[1])];
    return { s, k, box: [Math.min(...xs) - wide, Math.max(...xs) + wide, Math.min(...ys) - wide, Math.max(...ys) + wide] };
  });
  const depth = (x: number, y: number) => {
    let d = 1e6;
    for (const r of Object.values(rooms)) {
      // An oval with some shoulder, so that words fit: the distance to it is good to first order.
      const u = Math.abs(x - r.x) / (r.w / 2);
      const v = Math.abs(y - r.y) / (r.h / 2);
      // Most points are far from most rooms, and the powers below are what takes long.
      if (u > 4 || v > 4) continue;
      const k = (u ** SQUARE + v ** SQUARE) ** (1 / SQUARE);
      if (k > 4) continue;
      const slope = k < 1e-6 ? 1 : Math.hypot((u / k) ** (SQUARE - 1) / (r.w / 2), (v / k) ** (SQUARE - 1) / (r.h / 2));
      d = blend(d, (k - 1) / slope, fillet);
    }
    for (const { s, k, box } of all) {
      if (x < box[0] || x > box[1] || y < box[2] || y > box[3]) continue;
      let e = 1e6;
      for (let i = 1; i < s.length; i++) {
        const [ax, ay, ar] = s[i - 1];
        const [bx, by, br] = s[i];
        const vx = bx - ax;
        const vy = by - ay;
        const t = Math.max(0, Math.min(1, ((x - ax) * vx + (y - ay) * vy) / (vx * vx + vy * vy || 1)));
        const px = x - ax - t * vx;
        const py = y - ay - t * vy;
        e = Math.min(e, Math.sqrt(px * px + py * py) - (ar + (br - ar) * t));
      }
      if (e < d + k) d = blend(d, e, k);
    }
    return d;
  };
  const nx = Math.ceil(W / STEP) + 1;
  const ny = Math.ceil(H / STEP) + 1;
  const field = new Float64Array(nx * ny);
  for (let j = 0; j < ny; j++) for (let i = 0; i < nx; i++) field[j * nx + i] = i && j && i < nx - 1 && j < ny - 1 ? depth(i * STEP, j * STEP) : 9; // Nothing runs off the edge.

  return {
    name,
    width: W,
    height: H,
    ground,
    body: contour(field, nx, ny, 0, 40),
    // Lines as a printer leaves them, one layer inside the other, thinning out before the words begin.
    lines: [-3, -6, -9].map((v) => contour(field, nx, ny, v, 90)),
    rooms: Object.values(rooms).map((r) => ({ left: r.x, top: r.y, width: r.w, height: r.h, tone: r.tone, html: r.html })),
    routes: (spec.routes ?? []).map((r) => ({ left: (r[name][0] * W) / 100, top: r[name][1], html: inline(r.text) })),
  };
}

const f = (n: number) => String(Math.round(n * 10) / 10);

/** The curves on which the field takes a value, by marching squares, joined up and smoothed. */
function contour(field: Float64Array, nx: number, ny: number, level: number, least: number): string {
  const next = new Map<string, { p: P; to: string }>();
  const v = (i: number, j: number) => field[j * nx + i] - level;
  // A point on an edge of the grid, named by the edge.
  const across = (i: number, j: number): [string, P] => [`h${i},${j}`, [(i + v(i, j) / (v(i, j) - v(i + 1, j))) * STEP, j * STEP]];
  const down = (i: number, j: number): [string, P] => [`v${i},${j}`, [i * STEP, (j + v(i, j) / (v(i, j) - v(i, j + 1))) * STEP]];
  const join = (a: [string, P], b: [string, P]) => next.set(a[0], { p: a[1], to: b[0] });
  for (let j = 0; j < ny - 1; j++)
    for (let i = 0; i < nx - 1; i++) {
      const k = (v(i, j) < 0 ? 1 : 0) | (v(i + 1, j) < 0 ? 2 : 0) | (v(i + 1, j + 1) < 0 ? 4 : 0) | (v(i, j + 1) < 0 ? 8 : 0);
      if (k === 0 || k === 15) continue;
      const T = () => across(i, j);
      const B = () => across(i, j + 1);
      const L = () => down(i, j);
      const R = () => down(i + 1, j);
      // The inside stays on one hand, so that every curve closes.
      if (k === 1) join(L(), T());
      else if (k === 2) join(T(), R());
      else if (k === 3) join(L(), R());
      else if (k === 4) join(R(), B());
      else if (k === 5) (join(L(), T()), join(R(), B()));
      else if (k === 6) join(T(), B());
      else if (k === 7) join(L(), B());
      else if (k === 8) join(B(), L());
      else if (k === 9) join(B(), T());
      else if (k === 10) (join(T(), R()), join(B(), L()));
      else if (k === 11) join(B(), R());
      else if (k === 12) join(R(), L());
      else if (k === 13) join(R(), T());
      else join(T(), L());
    }
  let out = "";
  while (next.size) {
    const start = next.keys().next().value!;
    const loop: P[] = [];
    for (let at: string | undefined = start; at !== undefined; ) {
      const e = next.get(at);
      if (!e) break;
      next.delete(at);
      loop.push(e.p);
      at = e.to;
    }
    if (loop.length < least) continue;
    const pts = loop.filter((_, i) => i % 3 === 0);
    const half = (a: P, b: P): P => [(a[0] + b[0]) / 2, (a[1] + b[1]) / 2];
    const m0 = half(pts[pts.length - 1], pts[0]);
    out += `M${f(m0[0])} ${f(m0[1])}`;
    pts.forEach((p, i) => {
      const m = half(p, pts[(i + 1) % pts.length]);
      out += `Q${f(p[0])} ${f(p[1])} ${f(m[0])} ${f(m[1])}`;
    });
    out += "Z";
  }
  return out;
}
