export type Pt = [number, number];
/** A map of the plane that keeps distances: first over the x axis if `over`, then a turn about 0 by `turn` degrees, then the shift by `by`. */
export type Move = { turn: number; over: boolean; by: Pt };
export const mod = (a: number) => ((a % 360) + 360) % 360;
const EXACT: Record<number, number> = { 0: 1, 60: 0.5, 90: 0, 120: -0.5, 180: -1, 240: -0.5, 270: 0, 300: 0.5 };
export const cos = (d: number) => EXACT[mod(d)] ?? Math.cos((mod(d) * Math.PI) / 180);
export const sin = (d: number) => cos(d - 90);
const spin = (d: number, [x, y]: Pt): Pt => [cos(d) * x - sin(d) * y, sin(d) * x + cos(d) * y];
export const act = (f: Move, [x, y]: Pt): Pt => {
  const [u, v] = spin(f.turn, [x, f.over ? -y : y]);
  return [u + f.by[0], v + f.by[1]];
};
/** First f, then g. */
export function then(f: Move, g: Move): Move {
  return { turn: mod(g.over ? g.turn - f.turn : g.turn + f.turn), over: f.over !== g.over, by: act(g, f.by) };
}
export const STAY: Move = { turn: 0, over: false, by: [0, 0] };
export const about = (c: Pt, turn: number): Move => {
  const s = spin(turn, c);
  return { turn: mod(turn), over: false, by: [c[0] - s[0], c[1] - s[1]] };
};
/** The reflection that exchanges two different points. */
export function mirror(a: Pt, b: Pt): Move {
  const line = (Math.atan2(b[1] - a[1], b[0] - a[0]) * 180) / Math.PI + 90;
  const f: Move = { turn: mod(2 * line), over: true, by: [0, 0] };
  const s = act(f, a);
  return { ...f, by: [b[0] - s[0], b[1] - s[1]] };
}
const SMALL = 1e-7;
export const near = (a: Pt, b: Pt, e = 1e-6) => Math.hypot(a[0] - b[0], a[1] - b[1]) < e;
export type Kind =
  | { kind: "nothing" }
  | { kind: "shift"; by: Pt }
  | { kind: "turn"; centre: Pt; turn: number }
  | { kind: "reflection" | "glide"; at: Pt; line: number; along: Pt };
/** Which of the kinds a map is, with its centre or its line. */
export function kindOf(f: Move): Kind {
  const long = Math.hypot(...f.by) > SMALL;
  if (!f.over) {
    if (!mod(f.turn)) return long ? { kind: "shift", by: f.by } : { kind: "nothing" };
    // c − Ac = b
    const [p, r] = [1 - cos(f.turn), sin(f.turn)];
    const d = p * p + r * r;
    return { kind: "turn", turn: mod(f.turn), centre: [(p * f.by[0] - r * f.by[1]) / d, (r * f.by[0] + p * f.by[1]) / d] };
  }
  const line = mod(f.turn) / 2;
  const [ex, ey] = [cos(line), sin(line)];
  const t = f.by[0] * ex + f.by[1] * ey;
  const along: Pt = [t * ex, t * ey];
  return { kind: Math.abs(t) > SMALL ? "glide" : "reflection", line, along, at: [(f.by[0] - along[0]) / 2, (f.by[1] - along[1]) / 2] };
}

/** r about P, h about Q, r backwards, h backwards: the map after each of the four moves. */
export function rounds(p: Pt, a: number, r: Pt, b: number): Move[] {
  const out = [STAY];
  for (const m of [about(p, a), about(r, b), about(p, -a), about(r, -b)]) out.push(then(out[out.length - 1], m));
  return out;
}

/* ── One mirror for each tree ─────────────────────────────────────────────────────────────── */

/** Mirrors that lay the points P on the points Q, one point after the other; null where the point is right already. */
export function mirrors(p: Pt[], goal: Pt[]): { mirror: Move | null; after: Move }[] {
  let g = STAY;
  return p.map((x, i) => {
    const now = act(g, x);
    if (near(now, goal[i])) return { mirror: null, after: g };
    const s = mirror(now, goal[i]);
    g = then(g, s);
    return { mirror: s, after: g };
  });
}

/** For the king: the points halfway between 0 and (a, b), as a box from its lowest to its highest corner. */
export function halfway([a, b]: Pt): { far: number; box: [Pt, Pt]; one: boolean } {
  const far = Math.max(Math.abs(a), Math.abs(b));
  const r = far / 2;
  const box: [Pt, Pt] = [
    [Math.max(-r, a - r), Math.max(-r, b - r)],
    [Math.min(r, a + r), Math.min(r, b + r)],
  ];
  return { far, box, one: Math.abs(a) === Math.abs(b) };
}

/* ── A brooch of arrows ───────────────────────────────────────────────────────────────────── */

export type Arrow = [Pt, Pt];
/** An arrow, turned m times about 0, and, with mirrors, its images in the m mirrors too; each one once. */
export function brooch(one: Arrow, m: number, mirrored: boolean): Arrow[] {
  const all: Arrow[] = [];
  for (const over of mirrored ? [false, true] : [false])
    for (let k = 0; k < m; k++) {
      const f: Move = { turn: (360 * k) / m + (over ? 180 : 0), over, by: [0, 0] };
      const x = one.map((p) => act(f, p)) as Arrow;
      if (!all.some((y) => near(x[0], y[0]) && near(x[1], y[1]))) all.push(x);
    }
  return all;
}
/** All symmetries of a figure of arrows: how many turns, the one by 0° included, and the lines of the mirrors through 0. */
export function symmetries(all: Arrow[]): { turns: number; mirrors: Kind[] } {
  const [a, b] = all[0];
  const dir = (x: Arrow) => (Math.atan2(x[1][1] - x[0][1], x[1][0] - x[0][0]) * 180) / Math.PI;
  let turns = 0;
  const lines: Kind[] = [];
  for (const y of all)
    for (const over of [false, true]) {
      const f: Move = { turn: dir(y) + (over ? dir([a, b]) : -dir([a, b])), over, by: [0, 0] };
      const s = act(f, a);
      const g: Move = { ...f, by: [y[0][0] - s[0], y[0][1] - s[1]] };
      const fits = all.every((x) => {
        const [p, r] = x.map((z) => act(g, z));
        return all.some((z) => near(p, z[0]) && near(r, z[1]));
      });
      if (!fits) continue;
      if (over) lines.push(kindOf(g));
      else turns++;
    }
  return { turns, mirrors: lines };
}

/* ── Squared paper, and a corner between two nails ────────────────────────────────────────── */

const dot = (a: Pt, b: Pt) => a[0] * b[0] + a[1] * b[1];
const minus = (a: Pt, b: Pt): Pt => [a[0] - b[0], a[1] - b[1]];
/** The triangle 0, u, v: the squares of its sides, and twice its area. */
export const triangle = (u: Pt, v: Pt) => ({ squares: [dot(u, u), dot(v, v), dot(minus(u, v), minus(u, v))], area: Math.abs(u[0] * v[1] - u[1] * v[0]) });
/** The two places where the third corner would have to be. */
export const wanted = (u: Pt): [Pt, Pt] => [spin(60, u), spin(-60, u)];
/** The corner P between the nails A and B: the product of the vectors to them, the foot on AB, and the squares of its height and of the two pieces. */
export function corner(p: Pt, a: Pt, b: Pt) {
  const [x, y, n] = [minus(a, p), minus(b, p), minus(b, a)];
  const t = dot(minus(p, a), n) / dot(n, n);
  const m: Pt = [(a[0] + b[0]) / 2, (a[1] + b[1]) / 2];
  const none = !dot(x, x) || !dot(y, y);
  return { none, inner: dot(x, y), foot: [a[0] + t * n[0], a[1] + t * n[1]] as Pt, away: Math.sqrt(dot(minus(p, m), minus(p, m))), radius: Math.sqrt(dot(n, n)) / 2, angle: none ? 0 : (Math.acos(Math.max(-1, Math.min(1, dot(x, y) / Math.sqrt(dot(x, x) * dot(y, y))))) * 180) / Math.PI };
}
