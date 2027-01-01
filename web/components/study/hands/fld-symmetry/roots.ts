// The roots of some polynomials, and the permutations of them that come from automorphisms.

type Point = [number, number];
export type Case = { name: string; letters: string[]; at: Point[]; steps: number[][]; laws: { holds: (g: number, h: number) => boolean; says: string }[] };

const circle = (n: number, first = 0): Point[] => Array.from({ length: n - first }, (_, k) => [Math.cos((2 * Math.PI * (k + first)) / n), Math.sin((2 * Math.PI * (k + first)) / n)]);
const line = (xs: number[]): Point[] => xs.map((x) => [x, 0]);
const cos = (d: number) => 2 * Math.cos((d * Math.PI) / 180);

/** `steps` generate the group, as lists of images. `laws` tell the cases of a pair (s, t) apart, given the numbers of the two roots. */
export const CASES: Case[] = [
  {
    name: "X² − 2",
    letters: ["√2", "−√2"],
    at: line([Math.SQRT2, -Math.SQRT2]),
    steps: [[1, 0]],
    laws: [
      { holds: (s, t) => s === t, says: "t = s" },
      { holds: (s, t) => s !== t, says: "t = −s" },
    ],
  },
  {
    name: "X³ − 2",
    letters: ["c", "ωc", "ω²c"],
    at: circle(3),
    steps: [[1, 2, 0], [0, 2, 1]],
    laws: [
      { holds: (s, t) => s === t, says: "t = s" },
      { holds: (s, t) => s !== t, says: "t² + st + s² = 0" },
    ],
  },
  {
    name: "X³ − 3X + 1",
    letters: ["r", "r² − 2", "(r² − 2)² − 2"],
    at: line([cos(40), cos(80), cos(160)]),
    steps: [[1, 2, 0]],
    laws: [
      { holds: (s, t) => s === t, says: "t = s" },
      { holds: (s, t) => (t - s + 3) % 3 === 1, says: "t = s² − 2" },
      { holds: (s, t) => (t - s + 3) % 3 === 2, says: "t = −s − (s² − 2)" },
    ],
  },
  {
    name: "X⁴ − 2",
    letters: ["c", "ic", "−c", "−ic"],
    at: circle(4),
    steps: [[1, 2, 3, 0], [0, 3, 2, 1]],
    laws: [
      { holds: (s, t) => s === t, says: "t = s" },
      { holds: (s, t) => Math.abs(s - t) === 2, says: "t = −s" },
      { holds: (s, t) => (s - t) % 2 !== 0, says: "t² = −s²" },
    ],
  },
  {
    name: "X⁴ − 10X² + 1",
    letters: ["√2 + √3", "√3 − √2", "√2 − √3", "−√2 − √3"],
    at: line([Math.SQRT2 + Math.sqrt(3), Math.sqrt(3) - Math.SQRT2, Math.SQRT2 - Math.sqrt(3), -Math.SQRT2 - Math.sqrt(3)]),
    steps: [[1, 0, 3, 2], [2, 3, 0, 1]],
    laws: [
      { holds: (s, t) => s === t, says: "t = s" },
      { holds: (s, t) => s + t === 3, says: "t = −s" },
      { holds: (s, t) => (s ^ 1) === t, says: "st = 1" },
      { holds: (s, t) => (s ^ 2) === t, says: "st = −1" },
    ],
  },
];

/** All permutations that the steps generate. */
export function group(steps: number[][]) {
  const all = [steps[0].map((_, i) => i)];
  for (const g of all)
    for (const s of steps) {
      const next = g.map((i) => s[i]);
      if (!all.some((h) => h.join() === next.join())) all.push(next);
    }
  return all;
}
/** For each pair [s][t] the number of its orbit, counted from the first row. */
export function cases({ at, steps }: Case) {
  const g = group(steps);
  const n = at.length;
  const of = Array.from({ length: n }, () => Array<number>(n).fill(-1));
  let next = 0;
  for (let s = 0; s < n; s++)
    for (let t = 0; t < n; t++)
      if (of[s][t] < 0) {
        for (const p of g) of[p[s]][p[t]] = next;
        next++;
      }
  return { of, count: next };
}
