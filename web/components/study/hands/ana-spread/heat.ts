// Heat that starts in a few points of an endless rod, and the one bell with the same amount in the point 0.
export const bell = (t: number, x: number) => Math.exp((-x * x) / (4 * t)) / Math.sqrt(4 * Math.PI * t);
export type Lumps = number[];
/** The places of the lumps: -2, -1, 0, 1, 2 for five of them. */
export const at = (i: number, all: Lumps) => i - (all.length - 1) / 2;
export const total = (l: Lumps) => l.reduce((a, b) => a + b, 0);
export const heat = (l: Lumps, x: number, t: number) => l.reduce((s, m, i) => s + m * bell(t, x - at(i, l)), 0);
/** The largest difference to the bell with the same amount. Both are nearly 0 beyond the places looked at. */
export function apart(l: Lumps, t: number): number {
  const [m, reach] = [total(l), 3 + 7 * Math.sqrt(t)];
  let worst = 0;
  for (let i = -600; i <= 600; i++) {
    const x = (i / 600) * reach;
    worst = Math.max(worst, Math.abs(heat(l, x, t) - m * bell(t, x)));
  }
  return worst;
}
