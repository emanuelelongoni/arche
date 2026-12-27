// The mathematics of the pieces, without a page. A point is a pair [x, y].
export const add = (p, q, h = 1) => [p[0] + h * q[0], p[1] + h * q[1]];
export const sub = (p, q) => add(p, q, -1);
export const dot = (p, q) => p[0] * q[0] + p[1] * q[1];
export const cross = (p, q) => p[0] * q[1] - p[1] * q[0];
export const dist = (p, q) => Math.hypot(p[0] - q[0], p[1] - q[1]);
export const mix = (points, w) => points.reduce((s, p, i) => add(s, p, w[i]), [0, 0]);
export const some = (list, k) => (k === 0 ? [[]] : list.flatMap((x, i) => some(list.slice(i + 1), k - 1).map((r) => [x, ...r])));
const range = (n) => Array.from({ length: n }, (_, i) => i);
const EPS = 1e-9;

// Visits [from, to]
export const meet = (v, w) => Math.max(v[0], w[0]) <= Math.min(v[1], w[1]);
export const moment = (visits) => {
  const from = Math.max(...visits.map((v) => v[0])), to = Math.min(...visits.map((v) => v[1]));
  return from <= to ? [from, to] : null;
};

/** The weights with which c is a mix of two or three points, or null. */
export const weights = (c, points) => {
  const [p, q, s] = points;
  if (points.length === 1) return dist(c, p) < 1e-6 ? [1] : null;
  if (points.length === 2) {
    const d = sub(q, p), n = dot(d, d);
    if (n < EPS) return null;
    const t = dot(sub(c, p), d) / n;
    return t >= -1e-7 && t <= 1 + 1e-7 && dist(add(p, d, t), c) < 1e-4 ? [1 - t, t] : null;
  }
  const all = cross(sub(q, p), sub(s, p));
  if (Math.abs(all) < EPS) return null;
  const w = [cross(sub(q, c), sub(s, c)), cross(sub(s, c), sub(p, c)), cross(sub(p, c), sub(q, c))].map((x) => x / all);
  return w.every((x) => x >= -1e-7) ? w : null;
};

/** The smallest disc that covers the points, who holds it, and with which weights. */
export const coin = (points) => {
  let best = null;
  const test = (hold, c, w) => {
    const r = dist(c, points[hold[0]]);
    if ((!best || r < best.r - EPS) && points.every((p) => dist(p, c) <= r + 1e-7 * (1 + r))) best = { c, r, hold, w };
  };
  for (const h of some(range(points.length), 2)) test(h, mix(h.map((i) => points[i]), [0.5, 0.5]), [0.5, 0.5]);
  for (const h of some(range(points.length), 3)) {
    const [p, q, s] = h.map((i) => points[i]), u = sub(q, p), v = sub(s, p), d = 2 * cross(u, v);
    if (Math.abs(d) < EPS) continue;
    const c = add(p, [(v[1] * dot(u, u) - u[1] * dot(v, v)) / d, (u[0] * dot(v, v) - v[0] * dot(u, u)) / d]), w = weights(c, [p, q, s]);
    if (w) test(h, c, w);
  }
  return best;
};
/** How many groups of k points a disc of radius r can cover. */
export const covered = (points, k, r) => some(points, k).filter((g) => coin(g).r <= r + EPS).length;

/** Two camps of four points: numbers with the sum 0, and the point where the camps meet. */
export const camps = (p) => {
  const minor = (i, j, k) => cross(sub(p[j], p[i]), sub(p[k], p[i]));
  const a = [minor(1, 2, 3), -minor(0, 2, 3), minor(0, 1, 3), -minor(0, 1, 2)], P = a.reduce((s, x) => s + Math.max(x, 0), 0);
  if (P < EPS) return null;
  const plus = range(4).filter((i) => a[i] > 0), minus = range(4).filter((i) => a[i] < 0);
  return { a, plus, minus, point: mix(p, a.map((x) => Math.max(x, 0) / P)) };
};

// Shapes: { disc: [x, y], r } or { corners: [...] } in order round the shape
const onSegment = (x, p, q) => {
  const d = sub(q, p), n = dot(d, d);
  return add(p, d, n ? Math.min(1, Math.max(0, dot(sub(x, p), d) / n)) : 0);
};
const inside = (x, corners) => {
  const s = corners.map((p, i) => cross(sub(corners[(i + 1) % corners.length], p), sub(x, p)));
  return corners.length > 2 && (s.every((v) => v >= 0) || s.every((v) => v <= 0));
};
export const nearest = (shape, x) => {
  if (shape.disc) {
    const d = dist(x, shape.disc);
    return d <= shape.r ? x : add(shape.disc, sub(x, shape.disc), shape.r / d);
  }
  const c = shape.corners;
  if (inside(x, c)) return x;
  return c.map((p, i) => onSegment(x, p, c[(i + 1) % c.length])).reduce((a, b) => (dist(x, b) < dist(x, a) ? b : a));
};
export const moved = (shape, by) => (shape.disc ? { ...shape, disc: add(shape.disc, by) } : { corners: shape.corners.map((p) => add(p, by)) });
const low = (f, a, b, steps) => {
  const g = (Math.sqrt(5) - 1) / 2;
  let x = b - g * (b - a), y = a + g * (b - a), fx = f(x), fy = f(y);
  for (let i = 0; i < steps; i++) {
    if (fx <= fy) [b, y, fy, x] = [y, x, fx, y - g * (y - a)], (fx = f(x));
    else [a, x, fx, y] = [x, y, fy, x + g * (b - x)], (fy = f(y));
  }
  return (a + b) / 2;
};
/** The smallest disc that touches all shapes. If r is 0 they share the point c. */
export const touch = (shapes, [w, h]) => {
  const R = (x) => Math.max(...shapes.map((s) => dist(x, nearest(s, x))));
  const row = (x) => low((y) => R([x, y]), 0, h, 46), x = low((x) => R([x, row(x)]), 0, w, 46), c = [x, row(x)], r = R(c);
  if (r < 0.02) return { c, r: 0 };
  const points = shapes.map((s) => nearest(s, c)), rim = range(shapes.length).filter((i) => r - dist(points[i], c) < 0.05);
  let best = null;
  for (const k of [2, 3]) for (const hold of some(rim, k)) {
    const on = hold.map((i) => points[i]), w = near(c, on), gap = dist(mix(on, w), c);
    if (!best || gap < best.gap - 0.05) best = { hold, w, gap };
  }
  return { c, r, points, ...best };
};
/** Weights of the mix of the points that comes nearest to c. */
export const near = (c, points) => {
  const exact = points.length === 3 && weights(c, points);
  if (exact) return exact.map((x) => Math.max(0, x));
  let best = null;
  for (const [i, j] of some(range(points.length), 2)) {
    const q = onSegment(c, points[i], points[j]), l = dist(points[i], points[j]), t = l ? dist(points[i], q) / l : 0, w = points.map((_, k) => (k === i ? 1 - t : k === j ? t : 0));
    if (!best || dist(q, c) < best.d) best = { d: dist(q, c), w };
  }
  return best.w;
};

// Gates [x, low, high] and tracks [m, k]
export const through = ([x, a, b], [m, k]) => m * x + k >= a - EPS && m * x + k <= b + EPS;
/** The part of a convex polygon where f(p) = dot(n, p) - d is at least 0. */
export const clip = (poly, n, d) => {
  const f = (p) => dot(n, p) - d;
  return poly.flatMap((p, i) => {
    const q = poly[(i + 1) % poly.length], a = f(p), b = f(q), cut = a * b < 0 ? [add(p, sub(q, p), a / (a - b))] : [];
    return a >= 0 ? [p, ...cut] : cut;
  });
};
export const tracks = (gates, box) => gates.reduce((s, [x, a, b]) => clip(clip(s, [x, 1], a), [-x, -1], -b), box);
/** The smallest greatest error of a line for three points in order. */
export const error = ([p, q, s]) => {
  const t = (s[0] - q[0]) / (s[0] - p[0]);
  return Math.abs(q[1] - t * p[1] - (1 - t) * s[1]) / 2;
};

// Rooms: corners in order, the room on the left side of each wall
export const walls = (room) => room.map((p, i) => [p, room[(i + 1) % room.length]]);
export const pictures = (room) => walls(room).map(([p, q]) => mix([p, q], [0.5, 0.5]));
export const inRoom = (room, x) => {
  let odd = false;
  for (const [p, q] of walls(room)) {
    if (dist(x, onSegment(x, p, q)) < 1e-7) return true;
    if (p[1] > x[1] !== q[1] > x[1] && x[0] < p[0] + ((x[1] - p[1]) * (q[0] - p[0])) / (q[1] - p[1])) odd = !odd;
  }
  return odd;
};
/** Is the straight way from x to y in the room? */
export const sees = (room, x, y) => {
  const d = sub(y, x), cuts = [0, 1];
  for (const [p, q] of walls(room)) {
    const e = sub(q, p), n = cross(d, e);
    if (Math.abs(n) < EPS) for (const c of [p, q]) cuts.push(dot(sub(c, x), d) / (dot(d, d) || 1));
    else {
      const t = cross(sub(p, x), e) / n, s = cross(sub(p, x), d) / n;
      if (s > -1e-7 && s < 1 + 1e-7) cuts.push(t);
    }
  }
  const at = cuts.filter((t) => t >= 0 && t <= 1).sort((a, b) => a - b);
  return at.every((t, i) => !i || t - at[i - 1] < 1e-9 || inRoom(room, add(x, d, (t + at[i - 1]) / 2)));
};
/** The points on the inner side of all the walls. */
export const heart = (room, box, which = walls(room)) => which.reduce((s, [p, q]) => {
  const n = [p[1] - q[1], q[0] - p[0]];
  return s.length ? clip(s, n, dot(n, p)) : s;
}, box);
export const rooms = {
  star: [[566, 282], [445, 276], [341, 396], [309, 295], [114, 332], [180, 240], [31, 135], [216, 187], [268, 85], [391, 142], [499, 158], [414, 199]],
  wheel: [[361, 401], [191, 250], [43, 306], [210, 153], [82, 79], [355, 135], [424, 32], [427, 220], [597, 232], [324, 291]],
};

/** The least number of points on one side of a line through z, the line included, and the direction of the inner normal of this side. */
export const depth = (crowd, z) => {
  const away = crowd.map((p) => sub(p, z)), here = away.filter((v) => Math.hypot(...v) < 1e-7).length, rest = away.filter((v) => Math.hypot(...v) >= 1e-7);
  const turns = rest.flatMap((v) => { const a = Math.atan2(v[1], v[0]); return [a + Math.PI / 2, a - Math.PI / 2]; }).map((a) => (a + 4 * Math.PI) % (2 * Math.PI)).sort((a, b) => a - b);
  let best = { n: crowd.length, angle: 0, gap: 0 };
  turns.forEach((a, i) => {
    const b = i + 1 < turns.length ? turns[i + 1] : turns[0] + 2 * Math.PI, gap = b - a;
    if (gap < 1e-9) return;
    const angle = (a + b) / 2, u = [Math.cos(angle), Math.sin(angle)], n = here + rest.filter((v) => dot(u, v) > 0).length;
    if (n < best.n || (n === best.n && gap > best.gap)) best = { n, angle, gap };
  });
  return best;
};

/** Pairs of whole points whose middle is whole. */
export const whole = (points) => some(points, 2).filter(([p, q]) => (p[0] + q[0]) % 2 === 0 && (p[1] + q[1]) % 2 === 0);
