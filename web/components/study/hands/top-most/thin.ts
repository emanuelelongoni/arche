/** Closed sets without a disc, drawn in a disc of radius 1 around 0. Each of them goes through the middle. A set consists of single points and of
 * chains of straight pieces, whose corners lie on a grid of 1/GRID. The picture shows these corners exactly, and the tests below are about these
 * chains and points, not about the curves that they follow. */
export type P = [number, number];
/** Tenths of a unit of the picture, in which the large disc has the radius 205. */
export const GRID = 2050;
const TURN = [0.35, 1.1, 2.3, 0.9, 1.9, 2.8];

/** The points of the nth set, close enough together to be drawn as lines, in pieces. The fourth of six is a dust of single points. */
export function pieces(n: number): { dust: boolean; lines: P[][] } {
  const kind = n % 6;
  const t = TURN[kind] + 0.7 * Math.floor(n / 6);
  const snap = (v: number) => Math.round(v * GRID) / GRID;
  const turn = ([x, y]: P): P => [snap(x * Math.cos(t) - y * Math.sin(t)), snap(x * Math.sin(t) + y * Math.cos(t))];
  const along = (f: (s: number) => P, a: number, b: number, m = 240) => Array.from({ length: m + 1 }, (_, i) => turn(f(a + ((b - a) * i) / m)));
  if (kind === 0) return { dust: false, lines: [along((s) => [s, 0], -1.1, 1.1)] };
  if (kind === 1) return { dust: false, lines: [along((s) => [0.6 - 0.6 * Math.cos(s), 0.6 * Math.sin(s)], 0, 2 * Math.PI)] };
  if (kind === 2) return { dust: false, lines: [along((s) => [s, 0.28 * Math.sin(6 * s)], -1.1, 1.1)] };
  if (kind === 3) return { dust: true, lines: Array.from({ length: 49 }, (_, i) => [turn([((i % 7) - 3) * 0.34, (Math.floor(i / 7) - 3) * 0.34])]) };
  if (kind === 4) return { dust: false, lines: [along((s) => [s, 0], -1.1, 1.1), along((s) => [0, s], -1.1, 1.1)] };
  // A spiral towards the middle, up to a place near it, and the middle itself.
  return { dust: false, lines: [along((s) => [0.92 ** s * Math.cos(s), 0.92 ** s * Math.sin(s)], 0, 60, 900), [turn([0, 0])]] };
}

export type Room = "free" | "met" | "outside";
/** Whether a disc with its rim lies in the open disc of radius 1 and off the nth set. The centre and the radius are whole hundredths, the corners whole
 * parts of GRID, so everything is a whole number of 1/(2 GRID) and is compared without rounding. */
export function room(n: number, c: P, r: number): Room {
  const [i, j, k] = [c[0], c[1], r].map((v) => Math.round(v * 100));
  if (k >= 100 || i * i + j * j >= (100 - k) ** 2) return "outside";
  const one = (2 * GRID) / 100;
  const at = ([x, y]: P): P => [2 * Math.round(x * GRID) - one * i, 2 * Math.round(y * GRID) - one * j];
  const rr = (one * k) ** 2;
  const met = (a: P, b: P) => {
    const [u, v] = [b[0] - a[0], b[1] - a[1]];
    const [l, s] = [u * u + v * v, -(a[0] * u + a[1] * v)];
    if (s <= 0 || !l) return a[0] ** 2 + a[1] ** 2 <= rr;
    if (s >= l) return b[0] ** 2 + b[1] ** 2 <= rr;
    return (a[0] * b[1] - a[1] * b[0]) ** 2 <= rr * l;
  };
  return pieces(n).lines.some((l) => (l.length === 1 ? met(at(l[0]), at(l[0])) : l.slice(1).some((q, m) => met(at(l[m]), at(q))))) ? "met" : "free";
}
