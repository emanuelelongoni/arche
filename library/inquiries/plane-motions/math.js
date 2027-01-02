// The mathematics behind the pieces, without a page, so that check.mjs can test it.
export const rad = (d) => (d * Math.PI) / 180;
/** Numbers between 0 and 1 that are the same each time. */
export const dice = (seed) => () => (seed = (seed * 48271) % 2147483647) / 2147483647;

// A motion is [a, b, c, d, e, f]: (x, y) goes to (ax + cy + e, bx + dy + f), as in SVG.
export const go = ([a, b, c, d, e, f], [x, y]) => [a * x + c * y + e, b * x + d * y + f];
export const shift = (u, v) => [1, 0, 0, 1, u, v];
export const turn = ([x, y], t) => {
  const c = Math.cos(t), s = Math.sin(t);
  return [c, s, -s, c, x - c * x + s * y, y - s * x - c * y];
};
/** The reflection in the line through p in the direction t, then a shift by g along it. */
export const glide = ([x, y], t, g = 0) => {
  const c = Math.cos(2 * t), s = Math.sin(2 * t);
  return [c, s, s, -c, x - c * x - s * y + g * Math.cos(t), y - s * x + c * y + g * Math.sin(t)];
};
/** First m, then n. */
export const then_ = (m, n) => {
  const [e, f] = go(n, [m[4], m[5]]);
  return [n[0] * m[0] + n[2] * m[1], n[1] * m[0] + n[3] * m[1], n[0] * m[2] + n[2] * m[3], n[1] * m[2] + n[3] * m[3], e, f];
};
export const dist = (p, q) => Math.hypot(p[0] - q[0], p[1] - q[1]);
export const middle = (p, q) => [(p[0] + q[0]) / 2, (p[1] + q[1]) / 2];

/** The stakes and the treasure, in a picture whose second axis points down. */
export const island = (oak, pine, palm) => {
  const one = [oak[0] - (oak[1] - palm[1]), oak[1] + (oak[0] - palm[0])]; // go on by the way palm to oak, turned to the right
  const two = [pine[0] + (pine[1] - palm[1]), pine[1] - (pine[0] - palm[0])]; // turned to the left
  return { one, two, gold: middle(one, two) };
};

/** Where the lines p + su and q + tv meet. */
const cross = (p, u, q, v) => {
  const D = u[0] * v[1] - u[1] * v[0], s = ((q[0] - p[0]) * v[1] - (q[1] - p[1]) * v[0]) / D;
  return [p[0] + s * u[0], p[1] + s * u[1]];
};
/** The three points of Morley beside AB, BC and CA. */
export const thirds = (A, B, C) => {
  const to = (p, q) => Math.atan2(q[1] - p[1], q[0] - p[0]);
  const third = (p, q, r) => {
    let w = to(p, r) - to(p, q);
    w -= 2 * Math.PI * Math.round(w / (2 * Math.PI));
    return [Math.cos(to(p, q) + w / 3), Math.sin(to(p, q) + w / 3)]; // from p, a third of the way from q to r
  };
  return [cross(A, third(A, B, C), B, third(B, A, C)), cross(B, third(B, C, A), C, third(C, B, A)), cross(C, third(C, A, B), A, third(A, C, B))];
};

/** Rods: X, two pairs of triangles at X, and each far corner flat or folded back. */
export const lean = 2 * Math.asin(1 / (2 * Math.sqrt(3)));
export const rhombus = (X, direction, folded) => {
  const at = (r, t) => [X[0] + r * Math.cos(t), X[1] + r * Math.sin(t)];
  return { sides: [at(1, direction - Math.PI / 6), at(1, direction + Math.PI / 6)], far: folded ? X : at(Math.sqrt(3), direction) };
};

// Space: the axis is the third axis. A half turn about the line at the height h in the direction t, at right angles to the axis.
export const half = (h, t) => ([x, y, z]) => [Math.cos(2 * t) * x + Math.sin(2 * t) * y, Math.sin(2 * t) * x - Math.cos(2 * t) * y, 2 * h - z];

// Four points on a small grid.
export const squares = (pts) => pts.flatMap((p, i) => pts.slice(0, i).map((q) => (p[0] - q[0]) ** 2 + (p[1] - q[1]) ** 2)).sort((a, b) => a - b);
export const wanted = [1, 1, 2, 5, 5, 8];
/** Which of the two figures: do the two short distances share an end? */
export const shares = (pts) => pts.some((p) => pts.filter((q) => dist(p, q) === 1).length === 2);
export const root = (n) => (Number.isInteger(Math.sqrt(n)) ? String(Math.sqrt(n)) : `\\sqrt{${n}}`);

export const differences = (marks) => marks.flatMap((a) => marks.filter((b) => b < a).map((b) => a - b)).sort((a, b) => a - b);
