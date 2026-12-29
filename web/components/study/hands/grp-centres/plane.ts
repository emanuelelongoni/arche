/** Motions of the plane that turn or shift, as z ↦ e^(iα) z + b, and the patterns of the readings on centres. */
export type P2 = [number, number];
export type Motion = { deg: number; b: P2 };

export const spin = ([x, y]: P2, deg: number): P2 => {
  const a = (deg * Math.PI) / 180;
  return [x * Math.cos(a) - y * Math.sin(a), x * Math.sin(a) + y * Math.cos(a)];
};
export const add = (p: P2, q: P2, s = 1): P2 => [p[0] + s * q[0], p[1] + s * q[1]];
export const go = (m: Motion, p: P2): P2 => add(spin(p, m.deg), m.b);
/** First the second motion, then the first. */
export const after = (m: Motion, k: Motion): Motion => ({ deg: m.deg + k.deg, b: go(m, k.b) });
export const about = (c: P2, deg: number): Motion => ({ deg, b: add(c, spin(c, deg), -1) });

/** Where the sheet lies after 0, 1, … 4 of the four moves: back about q, back about p, forwards about q, forwards about p. */
export const fourMoves = (p: P2, q: P2, deg: number): Motion[] => {
  const out: Motion[] = [{ deg: 0, b: [0, 0] }];
  for (const [c, d] of [[q, -deg], [p, -deg], [q, deg], [p, deg]] as [P2, number][]) out.push(after(about(c, d), out[out.length - 1]));
  return out;
};

/** The arrows with m corners round a point, and the shortest arrow that two of them give, as a part of their length. */
export const shorter = (m: number): { length: number; how: "sum" | "difference" } | null => {
  const d = 2 * Math.sin(Math.PI / m);
  if (m === 5) return { length: 2 * Math.cos((2 * Math.PI) / 5), how: "sum" };
  return d < 1 - 1e-9 ? { length: d, how: "difference" } : null;
};

export type Pattern = { name: string; a: P2; b: P2; kinds: { order: number; at: P2[] }[]; sides: [P2, P2][] };
const H = Math.sqrt(3) / 2;
const mix = (a: P2, b: P2, s: number, t: number): P2 => [s * a[0] + t * b[0], s * a[1] + t * b[1]];
/** The centres in one cell, given in the basis of the shifts, and the sides that draw the pattern in one cell. */
const make = (name: string, a: P2, b: P2, kinds: [number, P2[]][], sides: [P2, P2][]): Pattern => ({
  name, a, b,
  kinds: kinds.map(([order, at]) => ({ order, at: at.map(([s, t]) => mix(a, b, s, t)) })),
  sides: sides.map(([p, q]) => [mix(a, b, ...p), mix(a, b, ...q)]),
});
const T = 1 / 3;
export const PATTERNS: Pattern[] = [
  make("Squared paper", [1, 0], [0, 1], [[4, [[0, 0]]], [4, [[0.5, 0.5]]], [2, [[0.5, 0], [0, 0.5]]]], [[[0, 0], [1, 0]], [[0, 0], [0, 1]]]),
  make("Honeycomb", [1.5, 0], [0.75, 1.5 * H], [[6, [[0, 0]]], [3, [[T, T], [2 * T, 2 * T]]], [2, [[0.5, 0], [0, 0.5], [0.5, 0.5]]]], [[[T, T], [2 * T, 2 * T]], [[T, T], [2 * T, -T]], [[T, T], [-T, 2 * T]]]),
  make("Slanted cells", [1.2, 0], [0.45, 0.95], [[2, [[0, 0]]], [2, [[0.5, 0]]], [2, [[0, 0.5]]], [2, [[0.5, 0.5]]]], [[[0, 0], [1, 0]], [[0, 0], [0, 1]]]),
];

/** The three groups with one reflection. An element that turns over is (x, y) ↦ (x + s, 2h − y): a reflection in the level line at the height h, then a shift by s. */
export const GROUPS = ["pm", "pg", "cm"] as const;
export type Name = (typeof GROUPS)[number];
const whole = (x: number) => Math.abs(x - Math.round(x)) < 1e-9;
const odd = (x: number) => whole(x) && Math.abs(Math.round(x)) % 2 === 1;
export const shifts = (g: Name, x: number, y: number) => (g === "cm" ? whole(2 * x) && whole(2 * y) && odd(2 * x) === odd(2 * y) : whole(x) && whole(y));
export const turnsOver = (g: Name, h: number, s: number) => (g === "pg" ? odd(2 * s) && whole(2 * h) : shifts(g, s, 2 * h));
/** The places of the flags: where the foot stands, and whether the flag is turned over. */
export const flags = (g: Name, x0: number, y0: number, w: number, h: number): { at: P2; over: boolean }[] => {
  const out: { at: P2; over: boolean }[] = [];
  for (let i = -2; i <= 2 * w + 2; i++)
    for (let j = -2; j <= 2 * h + 2; j++) {
      const [x, y] = [i / 2, j / 2];
      if (shifts(g, x, y)) out.push({ at: [x0 + x, y0 + y], over: false });
      if (turnsOver(g, y / 2, x)) out.push({ at: [x0 + x, y - y0], over: true });
    }
  return out;
};
