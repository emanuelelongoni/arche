export type P = readonly [x: number, y: number];

export const FIELDS = {
  hill: { name: "slope of a hill", at: ([x, y]: P): P => [x / 2, -y / 2], words: "The arrows point uphill on a saddle." },
  even: { name: "even wind", at: (): P => [1, 0], words: "The same arrow everywhere." },
  turning: { name: "turning wind", at: ([x, y]: P): P => [-y / 2, x / 2], words: "The arrows turn about the middle, and grow with the distance from it." },
  hole: { name: "round an island", at: ([x, y]: P): P => [-y / (x * x + y * y), x / (x * x + y * y)], words: "The arrows turn about the middle, and get shorter outwards." },
} as const;
export type FieldName = keyof typeof FIELDS;

const next = <T>(a: readonly T[], i: number) => a[(i + 1) % a.length];
/** The area inside a closed walk along straight lines, with its sign. */
export const area = (p: readonly P[]) => p.reduce((s, [x, y], i) => s + (x * next(p, i)[1] - next(p, i)[0] * y) / 2, 0);

/** The distance of the origin from a closed walk. */
export const clear = (p: readonly P[]) =>
  Math.min(
    ...p.map(([x, y], i) => {
      const [u, v] = next(p, i);
      const [dx, dy] = [u - x, v - y];
      const l = dx * dx + dy * dy;
      const t = l ? Math.min(1, Math.max(0, -(x * dx + y * dy) / l)) : 0;
      return Math.hypot(x + t * dx, y + t * dy);
    }),
  );

/** How often a closed walk that keeps clear of the origin runs round it. */
export const turns = (p: readonly P[]) => {
  const sum = p.reduce((s, [x, y], i) => {
    const [u, v] = next(p, i);
    return s + Math.atan2(x * v - y * u, x * u + y * v);
  }, 0);
  return Math.round(sum / (2 * Math.PI)) || 0;
};

/** The work round a closed walk along straight lines. */
export function work(field: FieldName, p: readonly P[]) {
  if (field === "turning") return area(p);
  if (field === "hole") return 2 * Math.PI * turns(p);
  return 0;
}

/** Pieces of the walk, each with the work on it, and what they add up to with the arrows and against them. */
export function pieces(field: FieldName, p: readonly P[], n = 60) {
  const f = FIELDS[field].at;
  const parts = p.flatMap(([x, y], i) => {
    const [u, v] = next(p, i);
    return Array.from({ length: n }, (_, k) => {
      const from: P = [x + ((u - x) * k) / n, y + ((v - y) * k) / n];
      const to: P = [x + ((u - x) * (k + 1)) / n, y + ((v - y) * (k + 1)) / n];
      const [a, b] = f([(from[0] + to[0]) / 2, (from[1] + to[1]) / 2]);
      // Round the island the work is the angle, and for the other fields the arrow in the middle of a piece is their mean.
      return { from, to, work: field === "hole" ? Math.atan2(from[0] * to[1] - from[1] * to[0], from[0] * to[0] + from[1] * to[1]) : a * (to[0] - from[0]) + b * (to[1] - from[1]) };
    });
  });
  return { parts, along: parts.reduce((s, q) => s + Math.max(0, q.work), 0), against: parts.reduce((s, q) => s + Math.min(0, q.work), 0) };
}
