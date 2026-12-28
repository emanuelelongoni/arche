/** The weighted average of the places, of their heights, and the height of the curve over the average. */
export function centre(x: number[], w: number[], f: (x: number) => number) {
  const at = x.reduce((s, v, i) => s + w[i] * v, 0);
  return { at, height: x.reduce((s, v, i) => s + w[i] * f(v), 0), curve: f(at) };
}

/** A forecast with the chance number i set to v, and the others changed by one factor so that the sum stays 1. */
export function state(q: number[], i: number, v: number) {
  const now = Math.min(0.94, Math.max(0.02, v));
  const rest = 1 - q[i];
  const next = q.map((c, k) => (k === i ? now : Math.max(0.02, (c * (1 - now)) / rest)));
  const sum = next.reduce((s, c) => s + c, 0);
  return next.map((c) => c / sum);
}

/** A whole turn, in parts that both seven and three equal corners need. */
export const TURN = 2520;
/** The angles at the centre between neighbouring corners, in radians. The corners go once around, in increasing order. */
export const angles = (corners: number[]) => corners.map((c, i) => (((i + 1 < corners.length ? corners[i + 1] : corners[0] + TURN) - c) / TURN) * 2 * Math.PI);
export const area = (t: number[]) => t.reduce((s, x) => s + Math.sin(x), 0) / 2;

/** The sums of the largest one, the two largest, and so on. */
export function stairs(v: number[]) {
  let sum = 0;
  return [...v].sort((a, b) => b - a).map((x) => (sum += x));
}
/** Whether the list x is spread at most as much as y. */
export function below(x: number[], y: number[]) {
  const [a, b] = [stairs(x), stairs(y)];
  return a[a.length - 1] === b[b.length - 1] && a.every((s, i) => s <= b[i]);
}
