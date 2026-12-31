// Equal balls round one ball: each is known by the direction from the middle ball to its centre, a unit vector.
export type Vec = [number, number, number];

export const dot = (a: Vec, b: Vec) => a[0] * b[0] + a[1] * b[1] + a[2] * b[2];
export const unit = (v: Vec): Vec => {
  const l = Math.hypot(...v) || 1;
  return [v[0] / l, v[1] / l, v[2] / l];
};
export const degrees = (c: number) => (Math.acos(Math.min(1, Math.max(-1, c))) * 180) / Math.PI;

/** Twelve balls: (0, ±1, ±t) and what comes from it by moving the coordinates round. t = 1 is the pile of oranges. */
export const twelve = (t: number): Vec[] =>
  [0, 1, 2].flatMap((turn) =>
    [1, -1].flatMap((a) =>
      [t, -t].map((b) => {
        const v = [0, a, b];
        return unit([v[(3 - turn) % 3], v[(4 - turn) % 3], v[(5 - turn) % 3]]);
      }),
    ),
  );
export const LAST = Math.sqrt(3);
export const GOLDEN = (1 + Math.sqrt(5)) / 2;

/** Two balls overlap if their directions form less than 60°. A little is allowed for rounding. */
const EPS = 1e-9;
export const overlap = (a: Vec, b: Vec) => dot(a, b) > 0.5 + EPS;
export const touch = (a: Vec, b: Vec) => Math.abs(dot(a, b) - 0.5) <= EPS;

/** The two balls that are nearest to each other, and the angle between their directions. */
export function nearest(points: Vec[]) {
  let best = { c: -2, i: 0, j: 0 };
  for (let j = 1; j < points.length; j++) for (let i = 0; i < j; i++) if (dot(points[i], points[j]) > best.c) best = { c: dot(points[i], points[j]), i, j };
  return { ...best, angle: degrees(best.c) };
}
/** For each ball, whether it overlaps another. */
export const crowded = (points: Vec[]) => points.map((p, i) => points.some((q, j) => i !== j && overlap(p, q)));
export const pairs = (points: Vec[]) => points.reduce((n, p, i) => n + points.slice(i + 1).filter((q) => overlap(p, q)).length, 0);

/** Thirteen to begin with: a spiral from one pole to the other. */
export const spiral = (n: number): Vec[] =>
  Array.from({ length: n }, (_, i) => {
    const z = 1 - (2 * i + 1) / n;
    const r = Math.sqrt(1 - z * z);
    const a = i * Math.PI * (3 - Math.sqrt(5));
    return [r * Math.cos(a), r * Math.sin(a), z];
  });

/** Push the balls apart. Every two repel each other, and the near ones more and more strongly. */
export function apart(points: Vec[], rounds = 9, steps = 160): Vec[] {
  let now = points.map((p, i) => unit([p[0] + 1e-5 * (i % 3), p[1] + 1e-5 * (i % 5), p[2]]));
  let best = now;
  let power = 4;
  for (let round = 0; round < rounds; round++, power *= 2) {
    let size = 0.2 / power;
    for (let s = 0; s < steps; s++, size *= 0.985) {
      const near = Math.sqrt(2 - 2 * nearest(now).c) || 1e-6;
      const push = now.map((p, i) => {
        const f: Vec = [0, 0, 0];
        now.forEach((q, j) => {
          if (i === j) return;
          const d = Math.max(1e-9, Math.hypot(p[0] - q[0], p[1] - q[1], p[2] - q[2]));
          const w = (near / d) ** power / d;
          for (let k = 0; k < 3; k++) f[k] += (p[k] - q[k]) * w;
        });
        const along = dot(f, p);
        return f.map((x, k) => x - along * p[k]) as Vec;
      });
      const most = Math.max(1e-12, ...push.map((f) => Math.hypot(...f)));
      now = now.map((p, i) => unit([p[0] + (size * push[i][0]) / most, p[1] + (size * push[i][1]) / most, p[2] + (size * push[i][2]) / most]));
      if (nearest(now).c < nearest(best).c) best = now;
    }
    now = best;
  }
  return best;
}

/** How the reader looks at it: turned about the upright axis, then tilted. x goes right, y up, z towards the reader. */
export type View = { yaw: number; tilt: number };
const turned = (a: number, b: number, w: number): [number, number] => [a * Math.cos(w) - b * Math.sin(w), a * Math.sin(w) + b * Math.cos(w)];
export function seen([x, y, z]: Vec, { yaw, tilt }: View): Vec {
  const [u, w] = turned(x, z, (yaw * Math.PI) / 180);
  const [v, d] = turned(y, w, (tilt * Math.PI) / 180);
  return [u, v, d];
}
export function unseen([u, v, d]: Vec, { yaw, tilt }: View): Vec {
  const [y, w] = turned(v, d, (-tilt * Math.PI) / 180);
  const [x, z] = turned(u, w, (-yaw * Math.PI) / 180);
  return [x, y, z];
}

/** 128 times the polynomial of the proof, from the ninth power down. */
const F128 = [546975, 0, -1158300, 0, 810810, 117040, -149660, -29664, 3039, -80];
export const score = (t: number) => F128.reduce((s, c) => s * t + c, 0) / 128;
export const SELF = 1095;
export const MEAN = 105;
export const BEHIND = -Math.SQRT1_2;

/** What one ball sees: itself, those more than 135° away from it, and all others. */
export function row(points: Vec[], i: number) {
  const c = points.map((p) => dot(points[i], p));
  const others = c.filter((_, j) => j !== i);
  const sum = (l: number[]) => l.reduce((s, t) => s + score(t), 0);
  const behind = others.filter((t) => t < BEHIND);
  return { products: others, count: behind.length, behind: sum(behind), rest: sum(others.filter((t) => t >= BEHIND)), all: SELF + sum(others) };
}
export const total = (points: Vec[]) => points.reduce((s, _, i) => s + row(points, i).all, 0);
