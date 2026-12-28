// Contour lines of a function on a rectangle, as short straight pieces.

export type Vec = [number, number];
export type Box = { x: [number, number]; y: [number, number] };

/** The pieces of the line on which f has the given height, found on a net of n by n small squares. */
export function contour(f: (x: number, y: number) => number, height: number, { x: [x0, x1], y: [y0, y1] }: Box, n = 64): [Vec, Vec][] {
  const at = (i: number, j: number): Vec => [x0 + ((x1 - x0) * i) / n, y0 + ((y1 - y0) * j) / n];
  const row = (j: number) => Array.from({ length: n + 1 }, (_, i) => f(...at(i, j)) - height);
  const out: [Vec, Vec][] = [];
  let low = row(0);
  for (let j = 0; j < n; j++) {
    const high = row(j + 1);
    for (let i = 0; i < n; i++) {
      const v = [low[i], low[i + 1], high[i + 1], high[i]];
      const p = [at(i, j), at(i + 1, j), at(i + 1, j + 1), at(i, j + 1)];
      const cuts: Vec[] = [];
      for (let k = 0; k < 4; k++) {
        const [a, b] = [v[k], v[(k + 1) % 4]];
        if (a > 0 === b > 0) continue;
        const [q, r, t] = [p[k], p[(k + 1) % 4], a / (a - b)];
        cuts.push([q[0] + t * (r[0] - q[0]), q[1] + t * (r[1] - q[1])]);
      }
      if (cuts.length === 2) out.push([cuts[0], cuts[1]]);
      if (cuts.length === 4) {
        // Two pieces in one square: the height in the middle says how they are joined.
        const middle = f((p[0][0] + p[1][0]) / 2, (p[0][1] + p[3][1]) / 2) - height > 0;
        const [a, b, c, d] = cuts;
        out.push(...((middle === v[0] > 0 ? [[a, b], [c, d]] : [[d, a], [b, c]]) as [Vec, Vec][]));
      }
    }
    low = high;
  }
  return out;
}

/** Such pieces as the path of a drawing, where P writes a point. */
export const trace = (pieces: [Vec, Vec][], P: (v: Vec) => string) => pieces.map(([a, b]) => `M${P(a)}L${P(b)}`).join("");

/** Server and browser must write the same digits. */
export const round = (v: number) => Math.round(v * 100) / 100;
/** A rectangle of the plane on a drawing of the given width and height, up being up: how to write a point, and how to read one back. */
export function frame({ x: [x0, x1], y: [y0, y1] }: Box, w: number, h: number, left = 0, top = 0) {
  const X = (x: number) => round(left + ((x - x0) / (x1 - x0)) * w);
  const Y = (y: number) => round(top + ((y1 - y) / (y1 - y0)) * h);
  return {
    X,
    Y,
    P: ([x, y]: Vec) => `${X(x).toFixed(1)} ${Y(y).toFixed(1)}`,
    back: (px: number, py: number): Vec => [x0 + ((px - left) / w) * (x1 - x0), y1 - ((py - top) / h) * (y1 - y0)],
  };
}
