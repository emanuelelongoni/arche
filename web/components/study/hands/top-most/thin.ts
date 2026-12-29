/** Closed sets without a disc, drawn in a disc of radius 1 around 0. Each of them goes through the middle. */
export type P = [number, number];
const TURN = [0.35, 1.1, 2.3, 0.9, 1.9, 2.8];

/** The points of the nth set, close enough together to be drawn as lines, in pieces. The fourth of six is a dust of single points. */
export function pieces(n: number): { dust: boolean; lines: P[][] } {
  const kind = n % 6;
  const t = TURN[kind] + 0.7 * Math.floor(n / 6);
  const turn = ([x, y]: P): P => [x * Math.cos(t) - y * Math.sin(t), x * Math.sin(t) + y * Math.cos(t)];
  const along = (f: (s: number) => P, a: number, b: number, m = 240) => Array.from({ length: m + 1 }, (_, i) => turn(f(a + ((b - a) * i) / m)));
  if (kind === 0) return { dust: false, lines: [along((s) => [s, 0], -1.1, 1.1)] };
  if (kind === 1) return { dust: false, lines: [along((s) => [0.6 - 0.6 * Math.cos(s), 0.6 * Math.sin(s)], 0, 2 * Math.PI)] };
  if (kind === 2) return { dust: false, lines: [along((s) => [s, 0.28 * Math.sin(6 * s)], -1.1, 1.1)] };
  if (kind === 3) return { dust: true, lines: Array.from({ length: 49 }, (_, i) => [turn([((i % 7) - 3) * 0.34, (Math.floor(i / 7) - 3) * 0.34])]) };
  if (kind === 4) return { dust: false, lines: [along((s) => [s, 0], -1.1, 1.1), along((s) => [0, s], -1.1, 1.1)] };
  // A spiral that winds round the middle for ever; the middle belongs to the set.
  return { dust: false, lines: [along((s) => [0.92 ** s * Math.cos(s), 0.92 ** s * Math.sin(s)], 0, 60, 900), [turn([0, 0])]] };
}

const toPiece = ([x, y]: P, [a, b]: P, [c, d]: P) => {
  const [u, v] = [c - a, d - b];
  const l = u * u + v * v;
  const s = l ? Math.min(1, Math.max(0, ((x - a) * u + (y - b) * v) / l)) : 0;
  return Math.hypot(x - a - s * u, y - b - s * v);
};
/** How far a point is from the nth set. */
export const away = (n: number, p: P) =>
  Math.min(...pieces(n).lines.map((l) => (l.length === 1 ? toPiece(p, l[0], l[0]) : Math.min(...l.slice(1).map((q, i) => toPiece(p, l[i], q))))));

export type Room = "free" | "met" | "outside";
/** Whether a disc with its rim lies in the open disc of radius 1 and off the nth set. */
export const room = (n: number, c: P, r: number): Room => (Math.hypot(...c) + r >= 1 ? "outside" : away(n, c) <= r ? "met" : "free");
