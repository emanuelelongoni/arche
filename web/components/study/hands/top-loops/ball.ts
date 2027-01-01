import type { P3 } from "./band.ts";
export const dot = (p: P3, q: P3) => p[0] * q[0] + p[1] * q[1] + p[2] * q[2];
export const unit = (p: P3): P3 => p.map((c) => c / Math.hypot(...p)) as P3;
/** A loop that wanders over a large part of the sphere. */
export const wild = (s: number): P3 => {
  const t = 2 * Math.PI * s;
  return unit([Math.cos(t) + 0.55 * Math.cos(5 * t), Math.sin(t) - 0.55 * Math.sin(5 * t), 1.1 * Math.sin(3 * t) + 0.25 * Math.cos(8 * t)]);
};
/** The short arc of a great circle from p to q, for the part u of it. They must not be opposite. */
export function arc(p: P3, q: P3, u: number): P3 {
  const w = Math.acos(Math.min(1, Math.max(-1, dot(p, q))));
  if (w < 1e-9) return p;
  return p.map((c, i) => (Math.sin((1 - u) * w) * c + Math.sin(u * w) * q[i]) / Math.sin(w)) as P3;
}
/** The largest distance found from the beginning of a piece, if the time is cut into n equal parts and 200 points of each are tried.
 * The loop has speed below 91 (the vector in wild has length at least 0.45 and speed below 2π·6.5), so the true value is less than 91 / (400 n) larger. */
export function reach(n: number): number {
  let most = 0;
  for (let k = 0; k < n; k++) for (let j = 1; j <= 200; j++) most = Math.max(most, 2 - 2 * dot(wild(k / n), wild((k + j / 200) / n)));
  return Math.sqrt(most);
}
