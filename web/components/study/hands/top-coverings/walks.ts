/** Closed walks of z in the plane, and how the angle of z − c changes along them. */
export type Walk = { name: string; cuts: boolean; at: (s: number) => [number, number] };
const round = (x: number, a: number, b: number, k: number) => (s: number): [number, number] => [x + a * Math.cos(2 * Math.PI * k * s), b * Math.sin(2 * Math.PI * k * s)];

export const WALKS: Walk[] = [
  { name: "around the segment", cuts: false, at: round(0, 3.6, 2.2, 1) },
  { name: "twice around it", cuts: false, at: (s) => [(3.3 + 0.5 * Math.cos(2 * Math.PI * s)) * Math.cos(4 * Math.PI * s), (2.2 + 0.4 * Math.cos(2 * Math.PI * s)) * Math.sin(4 * Math.PI * s)] },
  { name: "beside it", cuts: false, at: (s) => [1.2 * Math.cos(2 * Math.PI * s), 1.8 + 1.1 * Math.sin(2 * Math.PI * s)] },
  { name: "around 2 only", cuts: true, at: round(2, 1.3, 1.3, 1) },
];

const FINE = 720;
/** The angle of z − c after the part s of the walk, followed in small steps. */
export const angle = (w: Walk, c: number, s: number) => {
  const dir = (t: number) => {
    const [x, y] = w.at(t);
    return Math.atan2(y, x - c);
  };
  let a = dir(0);
  const n = Math.round(s * FINE);
  for (let k = 1; k <= n; k++) {
    const d = dir((k * s) / n) - dir(((k - 1) * s) / n);
    a += d - 2 * Math.PI * Math.round(d / (2 * Math.PI));
  }
  return a;
};
export const turns = (w: Walk, c: number) => Math.round((angle(w, c, 1) - angle(w, c, 0)) / (2 * Math.PI)) || 0;
