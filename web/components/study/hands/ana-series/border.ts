// Power series on the border of their circle, the rhythm of a lamp, and the weights (1 - x)x^k.

export type Z = [number, number];
export const POWERS = [0, 1, 2];
/** The partial sums of z^n / n^p for n = 1, ..., N, from 0 on. */
export function partial([a, b]: Z, p: number, N: number): Z[] {
  const out: Z[] = [[0, 0]];
  let [x, y] = [1, 0];
  for (let n = 1; n <= N; n++) {
    [x, y] = [x * a - y * b, x * b + y * a];
    out.push([out[n - 1][0] + x / n ** p, out[n - 1][1] + y / n ** p]);
  }
  return out;
}
/** With the size r/100 and the angle in degrees. */
export const point = (r: number, angle: number): Z => [Math.cos((angle * Math.PI) / 180) * (r / 100), Math.sin((angle * Math.PI) / 180) * (r / 100)];
export type Fate = "all" | "signs" | "none" | "away" | "round";
/** The part of the way through these points that lies in the square from lo to hi, as an SVG path. Every single step is cut at the edge, so that nothing is drawn that is not on the way. */
export function seen(way: Z[], lo: number, hi: number): string {
  const out: string[] = [];
  let last = "";
  for (let i = 1; i < way.length; i++) {
    const [p, q] = [way[i - 1], way[i]];
    let [from, to] = [0, 1];
    for (const c of [0, 1]) {
      const d = q[c] - p[c];
      if (d === 0) {
        if (p[c] < lo || p[c] > hi) from = 2;
        continue;
      }
      const [s, t] = [(lo - p[c]) / d, (hi - p[c]) / d];
      from = Math.max(from, Math.min(s, t));
      to = Math.min(to, Math.max(s, t));
    }
    if (from > to) continue;
    const [a, b] = [from, to].map((t) => (t === 1 ? q : [p[0] + t * (q[0] - p[0]), p[1] + t * (q[1] - p[1])]).map((v) => v.toFixed(1)).join(" "));
    out.push(a === last ? `L${b}` : `M${a}L${b}`);
    last = b;
  }
  return out.join("");
}
/** What the series does at the point: it converges absolutely ("all"), it has a value but not absolutely ("signs"), its terms have no bound ("none"), all steps go the same way and too far ("away"), or steps of the length 1 turn for ever ("round"). */
export function fate(r: number, angle: number, p: number): Fate {
  if (r < 100) return "all";
  if (r > 100) return "none";
  if (p === 2) return "all";
  if (angle % 360 === 0) return "away";
  return p === 1 ? "signs" : "round";
}
/** The share of steps at which the lamp is on. */
export const share = (on: boolean[]) => on.filter(Boolean).length / on.length;
/** The average of the repeated rhythm with the weights (1 - x)x^k. */
export const faded = (on: boolean[], x: number) => (on.reduce((s, v, k) => s + (v ? x ** k : 0), 0) * (1 - x)) / (1 - x ** on.length);
/** The average of the first n steps. */
export const plain = (on: boolean[], n: number) => Array.from({ length: n }, (_, k) => (on[k % on.length] ? 1 : 0) as number).reduce((a, b) => a + b, 0) / n;
