/** The solids of the readings on larger groups, what their turns move, and two groups of small matrices. */
import { act, group, read, turn, type Quat, type Vec } from "../grp-centres/space.ts";

/** Corner by corner, where it goes. Counted from 0. */
export type Perm = number[];
/** A permutation in cycles, counted from 1. */
export const cycles = (p: Perm): string => {
  const seen = new Set<number>();
  let out = "";
  p.forEach((_, i) => {
    const c: number[] = [];
    for (let j = i; !seen.has(j); j = p[j]) (seen.add(j), c.push(j + 1));
    if (c.length > 1) out += `(${c.join(" ")})`;
  });
  return out || "e";
};

/** The same with spaces at which no line breaks. */
export const whole = (p: Perm) => cycles(p).replaceAll(" ", "\u00a0");

/** Seen from outside at corner 4, the corners 1, 2, 3 go anticlockwise. */
export const TET: Vec[] = [[1, 1, 1], [-1, 1, -1], [1, -1, -1], [-1, -1, 1]];
const dot = (p: Vec, q: Vec) => p.reduce((t, x, i) => t + x * q[i], 0);
/** The place of the thing nearest to where v goes. With lines the sign does not count. */
export const moved = (q: Quat, things: Vec[], lines = false): Perm =>
  things.map((v) => {
    const w = act(q, v);
    const near = things.map((u) => (lines ? Math.abs(dot(u, w)) : dot(u, w)));
    return near.indexOf(Math.max(...near));
  });

/** Three half turns, then a turn by a third at each corner, anticlockwise from outside. */
export const TET_TURNS: { name: string; q: Quat }[] = [
  ...([[1, 2], [1, 3], [1, 4]] as const).map(([i, j]) => ({ name: `half ${i}${j}`, q: turn(TET[i - 1].map((x, k) => x + TET[j - 1][k]) as Vec, 180) })),
  ...TET.map((v, i) => ({ name: `third at ${i + 1}`, q: turn(v, 120) })),
];
export const made = (a: Quat, b: Quat) => group(a, b);
export const axis = (q: Quat): { at: Vec; half: boolean } | null => {
  const r = read(q);
  return r.axis && { at: r.axis, half: r.angle > 179 };
};

/** One end of each long diagonal of the cube with the corners ±1. */
export const DIAGONALS: Vec[] = [[1, 1, 1], [-1, 1, 1], [1, -1, 1], [1, 1, -1]];
export const AXES: Vec[] = [[1, 0, 0], [0, 1, 0], [0, 0, 1]];
export const CUBE_TURNS: { name: string; q: Quat }[] = [
  { name: "Quarter turn, upright axis", q: turn([0, 0, 1], 90) },
  { name: "Half turn, upright axis", q: turn([0, 0, 1], 180) },
  { name: "Third of a turn about a diagonal", q: turn([1, 1, 1], 120) },
  { name: "Half turn, axis through two edges", q: turn([0, 1, 1], 180) },
];

export type Classes = { name: string; order: number; classes: { name: string; size: number }[] };
export const CLASSES: Classes[] = [
  { name: "Icosahedron", order: 60, classes: [{ name: "half turns", size: 15 }, { name: "by 120°", size: 20 }, { name: "by 72°", size: 12 }, { name: "by 144°", size: 12 }] },
  { name: "Tetrahedron", order: 12, classes: [{ name: "half turns", size: 3 }, { name: "thirds, anticlockwise", size: 4 }, { name: "thirds, clockwise", size: 4 }] },
  { name: "Cube", order: 24, classes: [{ name: "quarter turns", size: 6 }, { name: "half turns, faces", size: 3 }, { name: "by 120°", size: 8 }, { name: "half turns, edges", size: 6 }] },
];

/** Matrices over the field with the numbers 0, 1, −1, written row by row. */
export type M2 = [number, number, number, number];
const red = (x: number) => ((((x + 1) % 3) + 3) % 3) - 1;
export const times = ([a, b, c, d]: M2, [e, f, g, h]: M2): M2 => [red(a * e + b * g), red(a * f + b * h), red(c * e + d * g), red(c * f + d * h)];
export const minus = (m: M2) => m.map((x) => red(-x)) as M2;
export const det = ([a, b, c, d]: M2) => red(a * d - b * c);
export const LINES: [number, number][] = [[1, 0], [0, 1], [1, 1], [1, -1]];
export const onLines = ([a, b, c, d]: M2): Perm => LINES.map(([x, y]) => {
  const [u, v] = [red(a * x + b * y), red(c * x + d * y)];
  return LINES.findIndex(([p, q]) => red(p * v - q * u) === 0);
});
export const orderOf = (m: M2) => {
  let [n, p] = [1, m];
  while (p.join() !== "1,0,0,1") [n, p] = [n + 1, times(p, m)];
  return n;
};

/** Seven people as the numbers 1 to 7. The third member of a committee is x ^ y. */
export const COMMITTEES = [[1, 2, 3], [1, 4, 5], [1, 6, 7], [2, 4, 6], [2, 5, 7], [3, 4, 7], [3, 5, 6]];
/** Where the people 1 to 7 go, if 1, 2 and 4 go to a, b and c. */
export const renaming = (a: number, b: number, c: number) => [1, 2, 3, 4, 5, 6, 7].map((x) => (x & 1 ? a : 0) ^ (x & 2 ? b : 0) ^ (x & 4 ? c : 0));
export const stay = (to: number[]) => ({
  people: to.flatMap((y, i) => (y === i + 1 ? [y] : [])),
  committees: COMMITTEES.filter((l) => l.every((x) => l.includes(to[x - 1]))),
});
