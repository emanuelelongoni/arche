/** A strip of cloth seen from the side: a smooth line through a few points, drawn as many short straight pieces. */
export type Point = readonly [number, number];
const PARTS = 24;

export function strip(through: readonly Point[]): Point[] {
  const last = through.length - 1;
  const at = (i: number) => through[Math.min(last, Math.max(0, i))];
  const all: Point[] = [];
  for (let i = 0; i < last; i++)
    for (let k = 0; k < PARTS; k++) {
      const t = k / PARTS;
      const [a, b, c, d] = [at(i - 1), at(i), at(i + 1), at(i + 2)];
      const f = (j: 0 | 1) => Math.round(50 * (2 * b[j] + (c[j] - a[j]) * t + (2 * a[j] - 5 * b[j] + 4 * c[j] - d[j]) * t * t + (3 * b[j] - a[j] - 3 * c[j] + d[j]) * t * t * t)) / 100;
      all.push([f(0), f(1)]);
    }
  return [...all, through[last]];
}

/** Where the line crosses the needle at p, from its beginning to its end: the height, and 1 if it runs to the right there, or -1. */
export function layers(line: readonly Point[], p: number) {
  const all: { y: number; sign: 1 | -1 }[] = [];
  let side = Math.sign(line[0][0] - p);
  let from = line[0];
  for (const q of line.slice(1)) {
    const now = Math.sign(q[0] - p);
    if (now && side && now !== side) {
      const t = (p - from[0]) / (q[0] - from[0]);
      all.push({ y: from[1] + t * (q[1] - from[1]), sign: now as 1 | -1 });
    }
    if (now) side = now;
    from = q;
  }
  return all;
}

/** Whether the needle comes close to a place where the line turns back. */
export const onFold = (line: readonly Point[], p: number, near: number) =>
  line.some((q, i) => i > 0 && i < line.length - 1 && (q[0] - line[i - 1][0]) * (line[i + 1][0] - q[0]) <= 0 && Math.abs(q[0] - p) < near);
