/** Figures around 0 that lie in the unit disc and touch its edge. `r` is the radius of the largest disc around 0 inside. */
type P = [number, number];
const turn = (n: number, k: number, from: number, r = 1): P => [r * Math.cos(from + (2 * Math.PI * k) / n), r * Math.sin(from + (2 * Math.PI * k) / n)];
const UP = -Math.PI / 2;
const star = Array.from({ length: 10 }, (_, k) => turn(10, k, UP, k % 2 ? 0.45 : 1));
/** How far the segment from p to q is from 0. */
export const far = ([a, b]: P, [c, d]: P) => {
  const [u, v] = [c - a, d - b];
  const t = Math.min(1, Math.max(0, -(a * u + b * v) / (u * u + v * v)));
  return Math.hypot(a + t * u, b + t * v);
};
const inner = (p: P[]) => Math.min(...p.map((q, i) => far(q, p[(i + 1) % p.length])));
const poly = (name: string, p: P[]) => ({ name, r: inner(p), p });
export const SHAPES: { name: string; r: number; p: P[] | null }[] = [
  { name: "disc", r: 1, p: null },
  poly("square", [0, 1, 2, 3].map((k) => turn(4, k, Math.PI / 4))),
  poly("triangle", [0, 1, 2].map((k) => turn(3, k, UP))),
  poly("star", star),
];
/** The path of figure i, `k` times as large as in the unit disc of radius R around (x, y). */
export const path = (i: number, k: number, R: number, x: number, y: number) => {
  const p = SHAPES[i].p;
  const n = (v: number) => v.toFixed(2);
  const s = k * R;
  return p ? "M" + p.map(([a, b]) => `${n(x + s * a)} ${n(y + s * b)}`).join("L") + "Z" : `M${n(x - s)} ${n(y)}a${n(s)} ${n(s)} 0 1 0 ${n(2 * s)} 0a${n(s)} ${n(s)} 0 1 0 ${n(-2 * s)} 0Z`;
};
