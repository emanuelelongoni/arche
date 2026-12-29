// A flash of lightning as a path of straight pieces, and when its parts are heard. Kilometres and seconds.
export type Point = [number, number];
export const SOUND = 1 / 3;
export const far = (a: Point, b: Point) => Math.hypot(a[0] - b[0], a[1] - b[1]);
/** The place of a straight piece that is nearest to the listener. */
export function nearest(a: Point, b: Point, who: Point): number {
  const [dx, dy] = [b[0] - a[0], b[1] - a[1]];
  const l = dx * dx + dy * dy;
  const t = l ? Math.min(1, Math.max(0, ((who[0] - a[0]) * dx + (who[1] - a[1]) * dy) / l)) : 0;
  return far([a[0] + t * dx, a[1] + t * dy], who);
}
/** The first and the last moment of the thunder. The furthest point of a straight piece is one of its ends. */
export function heard(path: Point[], who: Point): [number, number] {
  const near = Math.min(...path.slice(1).map((b, i) => nearest(path[i], b, who)));
  return [near / SOUND, Math.max(...path.map((p) => far(p, who))) / SOUND];
}
/** How loud it is in each short step of time: every piece of the same length is equally strong, and fades like 1 / distance. */
export function loud(path: Point[], who: Point, step: number, count: number): number[] {
  const out = Array(count).fill(0);
  const N = 800;
  path.slice(1).forEach((b, i) => {
    const a = path[i];
    const l = far(a, b);
    for (let k = 0; k < N; k++) {
      const s = (k + 0.5) / N;
      const r = far([a[0] + s * (b[0] - a[0]), a[1] + s * (b[1] - a[1])], who);
      const n = Math.floor(r / SOUND / step);
      if (n < count) out[n] += l / N / Math.max(r, 0.02);
    }
  });
  return out;
}
