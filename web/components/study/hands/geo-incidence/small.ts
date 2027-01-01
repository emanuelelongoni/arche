// Points, lines, distances and triangles. Without React, so that a test can read it.

export type P = readonly [number, number];
export const cross = (a: P, b: P, c: P) => (b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0]);
const pairs = (n: number) => Array.from({ length: n }, (_, i) => Array.from({ length: i }, (_, j) => [j, i] as const)).flat();

/** The lines through two or more of the points, each as the list of the points on it. */
export const lines = (p: readonly P[]): number[][] =>
  pairs(p.length).flatMap(([i, j]) => {
    const on = p.flatMap((q, k) => (cross(p[i], p[j], q) ? [] : [k]));
    return on[0] === i && on[1] === j ? [on] : [];
  });

/** The pair of a line and a point off it with the smallest distance. By Kelly's proof the line has two points. */
export function closest(p: readonly P[]): { line: number[]; point: number; d2: number } | null {
  let best: { line: number[]; point: number; d2: number } | null = null;
  for (const line of lines(p)) {
    const [a, b] = [p[line[0]], p[line[1]]];
    const n = (a[0] - b[0]) ** 2 + (a[1] - b[1]) ** 2;
    p.forEach((q, k) => {
      const d2 = cross(a, b, q) ** 2 / n;
      if (d2 && (!best || d2 < best.d2 - 1e-12)) best = { line, point: k, d2 };
    });
  }
  return best;
}

/** Do the segments ab and cd cross in a point that is inside both? */
export const meet = (a: P, b: P, c: P, d: P) => cross(a, b, c) * cross(a, b, d) < 0 && cross(c, d, a) * cross(c, d, b) < 0;

/** What is left of all segments between the points of `on`: the edges and the pairs of them that cross. */
export function drawing(p: readonly P[], on: readonly number[]) {
  const edges = pairs(on.length).map(([i, j]) => [on[i], on[j]] as const);
  let crossings = 0;
  edges.forEach(([a, b], i) => edges.slice(0, i).forEach(([c, d]) => (crossings += +meet(p[a], p[b], p[c], p[d]))));
  return { edges, crossings };
}

/** The arrows with whole coordinates whose length has the square m. */
export function arrows(m: number): P[] {
  const r = Math.floor(Math.sqrt(m));
  const all = Array.from({ length: 2 * r + 1 }, (_, i) => i - r);
  return all.flatMap((x) => all.flatMap((y) => (x * x + y * y === m ? [[x, y] as const] : [])));
}
/** How often the distance √m occurs among k by k crossings. */
export const often = (m: number, k: number) => arrows(m).reduce((s, [x, y]) => s + Math.max(0, k - Math.abs(x)) * Math.max(0, k - Math.abs(y)), 0) / 2;
/** The square of the most frequent distance, for 2 ≤ k ≤ 40. */
export function favourite(k: number) {
  let best = 1;
  for (let m = 2; m <= 2 * (k - 1) ** 2 && m < 800; m++) if (often(m, k) > often(best, k)) best = m;
  return best;
}

export const sums = (a: readonly number[]) => new Set(a.flatMap((x) => a.map((y) => x + y))).size;
export const products = (a: readonly number[]) => new Set(a.flatMap((x) => a.map((y) => x * y))).size;

/** The corners of the hull, turning to the left. */
export function hull(points: readonly P[]): P[] {
  const s = [...points].sort((a, b) => a[0] - b[0] || a[1] - b[1]);
  const half = (q: P[]) => {
    const h: P[] = [];
    for (const x of q) {
      while (h.length > 1 && cross(h[h.length - 2], h[h.length - 1], x) <= 0) h.pop();
      h.push(x);
    }
    return h.slice(0, -1);
  };
  return [...half(s), ...half(s.reverse())];
}
/** The lattice points of a convex polygon with whole corners in the order of `hull`, inside and on the boundary. */
export function lattice(h: readonly P[]) {
  const [inside, edge]: [P[], P[]] = [[], []];
  const [x0, x1, y0, y1] = [0, 1].flatMap((k) => [Math.min(...h.map((p) => p[k])), Math.max(...h.map((p) => p[k]))]);
  for (let x = x0; x <= x1; x++)
    for (let y = y0; y <= y1; y++) {
      const s = h.map((p, i) => cross(p, h[(i + 1) % h.length], [x, y]));
      if (s.every((v) => v > 0)) inside.push([x, y]);
      else if (s.every((v) => v >= 0)) edge.push([x, y]);
    }
  return { inside, edge };
}
/** The segments between two of the points that contain no third one. */
export const free = (p: readonly P[]) =>
  pairs(p.length)
    .map(([i, j]) => [p[i], p[j]] as [P, P])
    .filter(([a, b]) => !p.some((q) => q !== a && q !== b && !cross(a, b, q) && (q[0] - a[0]) * (q[0] - b[0]) + (q[1] - a[1]) * (q[1] - b[1]) < 0));
/** Cut the hull of the points into triangles without further points: take the segments in the order of `key` that cross none before. */
export function cut(p: readonly P[], key: (a: P, b: P) => number): [P, P][] {
  const order = free(p)
    .map((e) => ({ e, k: key(...e) }))
    .sort((s, t) => s.k - t.k);
  const kept: [P, P][] = [];
  for (const { e } of order) if (!kept.some((g) => meet(...e, ...g))) kept.push(e);
  return kept;
}
