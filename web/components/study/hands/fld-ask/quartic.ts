/** What the theorems on the group of an equation give for x⁴ + px² + qx + r with whole coefficients. */
import { cubic, wholeRoots } from "../fld-draw/draw.ts";
import { type C, roots as solve } from "../fld-adjoin/quartic-roots.ts";
import { bunches } from "../fld-between/between.ts";
import { GROUPS, PERMUTATIONS, pairing } from "./ask.ts";

export type Own = { p: number; q: number; r: number };
export const FIRST: Own = { p: 0, q: -1, r: -1 };
export const FAR = 12;

/** The power sums P(0), …, P(n) of the four roots, by Newton's rule. */
export function sums({ p, q, r }: Own, n: number) {
  const P = [4, 0, -2 * p, -3 * q];
  for (let k = 4; k <= n; k++) P.push(-p * P[k - 2] - q * P[k - 3] - r * P[k - 4]);
  return P.slice(0, n + 1);
}

const square = (n: number) => n >= 0 && Math.round(Math.sqrt(n)) ** 2 === n;

/** The cubic resolvent, the constant term first. */
export const resolvent = ({ p, q, r }: Own) => cubic(0, p, q, r);

/** The discriminant of the quartic, which is that of its cubic. */
export function discriminant(f: Own) {
  const [e, c, b] = resolvent(f);
  return b * b * c * c - 4 * c ** 3 - 4 * b ** 3 * e - 27 * e * e + 18 * b * c * e;
}

/** Two factors with whole coefficients, the constant term first, or null. By the lemma of Gauss there are then none with fractions either. */
export function factors({ p, q, r }: Own): number[][] | null {
  const [x] = wholeRoots([r, q, p, 0, 1]);
  if (x !== undefined) return [[-x, 1], [q + x * (p + x * x), p + x * x, x, 1]];
  // (x² + ux + v)(x² − ux + w) with v + w = p + u², u(w − v) = q and vw = r.
  for (let u = 0; u * u <= 4 * (Math.abs(p) + 2 * Math.abs(r) + 2); u++) {
    const s = p + u * u;
    if (u ? q % u : q) continue;
    const d = u ? [q / u] : square(s * s - 4 * r) ? [Math.round(Math.sqrt(s * s - 4 * r))] : [];
    for (const t of d) if ((s + t) % 2 === 0 && (s * s - t * t) / 4 === r) return [[(s - t) / 2, u, 1], [(s + t) / 2, -u, 1]];
  }
  return null;
}

/** The place of the group in GROUPS, for an irreducible quartic. */
export function which(f: Own) {
  const D = discriminant(f);
  const whole = wholeRoots(resolvent(f));
  if (!whole.length) return square(D) ? 1 : 0;
  if (whole.length === 3) return 4;
  // Over the field of the cubic, which arises from √D: is a rational number a square there?
  const there = (n: number) => square(n) || square(n * D);
  const [b] = whole;
  return there(b * b - 4 * f.r) && there(b - f.p) ? 3 : 2;
}
export const size = (g: number) => PERMUTATIONS.filter(GROUPS[g].has).length;

const near = (a: C, b: C) => Math.hypot(a[0] - b[0], a[1] - b[1]);
export const roots = ({ p, q, r }: Own): C[] => solve(p, q, r);

const words = (list: number[]) => list.map((k) => k + 1).join(", ").replace(/, (\d+)$/, " and $1");

/** Which roots are equal, in words. The roots are found by approximation, so whether two are equal at all is asked of the discriminant. */
export function equal(f: Own, at: C[]): string[] {
  if (discriminant(f)) return [];
  const left = [0, 1, 2, 3], out: string[] = [];
  while (left.length) {
    const [k] = left, all = left.filter((i) => near(at[i], at[k]) < 1e-3);
    for (const i of all) left.splice(left.indexOf(i), 1);
    if (all.length > 1) out.push(`The roots ${words(all)} are equal.`);
  }
  return out;
}

/** Half of the width of a label, a little more than it takes in the browser. */
export const half = (text: string) => 11 * text.split(", ").length - 5;
type Label = { text: string; x: number; y: number };
/** How far a point is from the box that a label fills. */
export const away = ([a, b]: number[], { text, x, y }: Label) => Math.hypot(Math.max(0, Math.abs(a - x) - half(text)), Math.max(0, y - 12 - b, b - y - 2));

/** The places that a label can take beside its points: first on the side away from the axis, then on the other side, to the right and to the left. */
const places = (b: number[][], axis: number, middle: number, points: number[][]): Label[] => {
  const list = [...b].sort((u, v) => Math.round(u[0] - v[0]) || points.indexOf(u) - points.indexOf(v)), text = list.map((p) => points.indexOf(p) + 1).join(", ");
  const xs = b.map((p) => p[0]), ys = b.map((p) => p[1]), mean = (l: number[]) => l.reduce((s, a) => s + a, 0) / l.length;
  const [x, y] = [mean(xs), mean(ys)], above = { text, x, y: Math.min(...ys) - 11 }, below = { text, x, y: Math.max(...ys) + 21 };
  const beside = [{ text, x: Math.max(...xs) + 9 + half(text), y: y + 5 }, { text, x: Math.min(...xs) - 9 - half(text), y: y + 5 }];
  // A label on one of the two axes is hard to read, so these places come last.
  const crosses = (l: Label) => +(Math.abs(l.x - middle) < half(text) || (l.y > axis && l.y < axis + 12));
  return [...(y > axis + 0.5 ? [below, above] : [above, below]), ...beside].sort((l, m) => crosses(l) - crosses(m));
};

/** The numbers of the roots beside their points in the picture, from left to right, where the axes cross at (middle, axis). Points that touch get one place with all their numbers. A label meets no other label, and no mark is nearer to it than its own. Where this is not possible, the two nearest bunches share a label. */
export function numbers(points: number[][], axis: number, middle: number): Label[] {
  const free = (l: Label, b: number[][]) => {
    const own = Math.min(...b.map((p) => away(p, l)));
    return l.y >= 12 && l.y <= 2 * axis - 2 && points.every((p) => b.includes(p) || away(p, l) > own + 2);
  };
  const meet = (l: Label, m: Label) => Math.abs(l.y - m.y) < 17 && Math.abs(l.x - m.x) < half(l.text) + half(m.text);
  const put = (choices: Label[][], done: Label[]): Label[] | undefined => {
    if (done.length === choices.length) return done;
    for (const l of choices[done.length]) {
      const all = done.some((m) => meet(l, m)) ? undefined : put(choices, [...done, l]);
      if (all) return all;
    }
  };
  let all = bunches(points, 14);
  for (;;) {
    const found = put(all.map((b) => places(b, axis, middle, points).filter((l) => free(l, b))), []);
    if (found) return found;
    if (all.length === 1) return [places(all[0], axis, middle, points)[0]];
    const far = (b: number[][], c: number[][]) => Math.min(...b.flatMap((p) => c.map((r) => Math.hypot(p[0] - r[0], p[1] - r[1]))));
    const [b, c] = all.flatMap((b, i) => all.slice(i + 1).map((c) => [b, c])).sort((u, v) => far(u[0], u[1]) - far(v[0], v[1]))[0];
    all = [...all.filter((d) => d !== b && d !== c), [...b, ...c]];
  }
}

const three = (x: number) => Math.abs(x).toFixed(3);
/** A root with three decimals, such as 0.577 + 0.021i. */
export const decimals = ([x, y]: C) => {
  const re = `${x <= -0.0005 ? "−" : ""}${three(x)}`;
  return Math.abs(y) < 0.0005 ? re : `${re} ${y < 0 ? "−" : "+"} ${three(y)}i`;
};
/** The roots whose numbers stand together at one place of the picture, each with its value. */
export const together = (labels: { text: string }[], at: C[]) =>
  labels.filter(({ text }) => text.includes(",")).flatMap(({ text }) => text.split(", ").map((n) => ({ n: +n, value: decimals(at[+n - 1]) })));

/** The permutations s of the four roots in the group: the symmetry carries the root i to the root s[i]. */
export function symmetries(f: Own, at: C[]) {
  const g = which(f);
  if (g !== 2 && g !== 3) return PERMUTATIONS.filter(GROUPS[g].has);
  // The rational value β belongs to one pairing. Its pairs are the diagonals of the square.
  const [b] = wholeRoots(resolvent(f));
  const m = ([a, c]: C, [d, e]: C): C => [a * d - c * e, a * e + c * d];
  const off = [1, 2, 3].map((k) => {
    const [i, j] = [1, 2, 3].filter((n) => n !== k);
    const [u, v] = [m(at[0], at[k]), m(at[i], at[j])];
    return near([u[0] + v[0], u[1] + v[1]], [b, 0]);
  });
  const k = off.indexOf(Math.min(...off)) + 1;
  const [i, j] = [1, 2, 3].filter((n) => n !== k);
  const corner = [0, i, k, j];
  return PERMUTATIONS.filter((s) => pairing(s, k) === k).filter((s) => {
    if (g === 2) return true;
    const turn = corner.map((c) => corner.indexOf(s[c]));
    return turn.every((a, n) => (a - turn[0] - n + 8) % 4 === 0);
  });
}
