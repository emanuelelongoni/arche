// The five roots of x^5 - 5x + t, and a short formula, while t is carried through the plane.
//
// Two roots meet only for t = 4, 4i, -4, -4i. From each of these four crosses a cut runs outwards. In the plane without
// the cuts each root and each function of the formula has one value, reached on the segment from 0. So a trip is known
// completely by its end and by the cuts it has crossed, in their order.
import { cross, mul, polar, size, sub, type Point } from "../ana-complex/loops.ts";

/** Cut 0 to 3, and 1 if it is crossed counterclockwise, else -1. */
export type Crossing = readonly [cut: number, way: 1 | -1];
export type Trip = { t: Point; word: readonly Crossing[]; trail: readonly Point[]; hit: boolean };

const UNIT: Point[] = [[1, 0], [0, 1], [-1, 0], [0, -1]];
export const CROSSES: Point[] = UNIT.map(([x, y]) => [4 * x, 4 * y]);
export const HOME: Trip = { t: [0, 0], word: [], trail: [], hit: false };

const add = ([a, b]: Point, [c, d]: Point): Point => [a + c, b + d];
const by = (k: number, [a, b]: Point): Point => [k * a, k * b];
const over = (p: Point, q: Point): Point => by(1 / (q[0] ** 2 + q[1] ** 2), mul(p, [q[0], -q[1]]));
const root = (z: Point): Point => polar(Math.sqrt(size(z)), Math.atan2(z[1], z[0]) / (4 * Math.PI));
const log = (z: Point): Point => [Math.log(size(z)), Math.atan2(z[1], z[0])];

/** One straight step of t. It is refused if it leads through a cross. A trip that is taken back disappears from the word. */
export function go(trip: Trip, to: Point): Trip {
  const from = trip.t;
  const met: { at: number; c: Crossing }[] = [];
  for (const [k, u] of UNIT.entries()) {
    const [a, b] = [cross(u, from), cross(u, to)];
    const along = (p: Point) => p[0] * u[0] + p[1] * u[1];
    // The segment touches the line of the cut at one point, or lies on it.
    if (a === 0 && b === 0) {
      if (Math.min(along(from), along(to)) <= 4 && Math.max(along(from), along(to)) >= 4) return { ...trip, hit: true };
      continue;
    }
    if (a * b > 0) continue;
    const s = a / (a - b);
    const where = along(add(from, by(s, sub(to, from))));
    if (Math.abs(where - 4) < 1e-9) return { ...trip, hit: true };
    // A point on the cut counts to the side that comes later counterclockwise.
    if (where > 4 && a >= 0 !== b >= 0) met.push({ at: s, c: [k, b >= 0 ? 1 : -1] });
  }
  met.sort((p, q) => p.at - q.at);
  const word = [...trip.word];
  for (const { c } of met) {
    const last = word.at(-1);
    if (last && last[0] === c[0] && last[1] === -c[1]) word.pop();
    else word.push(c);
  }
  const trail = size(from) === 0 ? [from, to] : [...trip.trail, to].slice(-600);
  return { t: to, word, trail, hit: false };
}

const ROUND: Point[] = [[2.8, -0.35], [3.6, -1.2], [4.8, -1.1], [5.4, 0], [4.8, 1.1], [3.6, 1.2], [2.8, 0.35], [0, 0]];
/** From 0 once round a cross and back to 0. */
export function loop(trip: Trip, [k, way]: Crossing): Trip {
  const way2 = way > 0 ? ROUND : [...ROUND.slice(0, -1).reverse(), ROUND[ROUND.length - 1]];
  return way2.reduce<Trip>((at, p) => go(at, mul(p, UNIT[k])), { ...trip, t: [0, 0] });
}
export const back = (w: readonly Crossing[]): Crossing[] => w.map(([k, s]): Crossing => [k, s > 0 ? -1 : 1]).reverse();
export const commutator = (a: readonly Crossing[], b: readonly Crossing[]): Crossing[] => [...a, ...b, ...back(a), ...back(b)];
export const FOUR = commutator([[0, 1]], [[1, 1]]);
export const SIXTEEN = commutator(FOUR, commutator([[2, 1]], [[3, 1]]));

/** Where each root has gone: root i stands on the sheet `places(word)[i]`. A cut exchanges the middle sheet 0 with one other. */
export const places = (word: readonly Crossing[]) =>
  [0, 1, 2, 3, 4].map((i) => word.reduce((p, [k]) => (p === 0 ? k + 1 : p === k + 1 ? 0 : p), i));

/** A little beside the cut, on the side to which a point of the cut belongs. */
const beside = (t: Point): Point => {
  const k = UNIT.findIndex((u) => Math.abs(cross(u, t)) < 1e-9 && t[0] * u[0] + t[1] * u[1] > 4);
  return k < 0 ? t : add(t, by(1e-6, UNIT[(k + 1) % 4]));
};
const FIRST: Point[] = [[0, 0], ...UNIT.map((u) => by(5 ** 0.25, u))];
/** The five roots for t, followed on the segment from 0: the middle one first, then right, up, left, down. */
export function sheets(at: Point): Point[] {
  const t = beside(at);
  const steps = 160;
  let x = FIRST;
  for (let j = 1; j <= steps; j++) {
    // Close to the end smaller steps, for the end may lie near a cross.
    const s = by(1 - (1 - j / steps) ** 2, t);
    x = x.map((z) => {
      for (let n = 0; n < 6; n++) {
        const z4 = mul(mul(z, z), mul(z, z));
        const slope: Point = [5 * z4[0] - 5, 5 * z4[1]];
        if (size(slope) < 1e-12) break;
        z = sub(z, over(add(sub(mul(z4, z), by(5, z)), s), slope));
      }
      return z;
    });
  }
  return x;
}
export const roots = ({ t, word }: Pick<Trip, "t" | "word">): Point[] => {
  const x = sheets(t);
  return places(word).map((p) => x[p]);
};

const C = root([1, -1]);
/** How often the trip has gone round each cross, counterclockwise. */
export const rounds = (word: readonly Crossing[]) => UNIT.map((_, k) => word.reduce((n, c) => n + (c[0] === k ? c[1] : 0), 0));
/** The four lines of the formula: a square root, a logarithm, an integral, and a square root of an expression with the first. */
export function formula({ t: at, word }: Pick<Trip, "t" | "word">): Point[] {
  const t = beside(at);
  const n = rounds(word);
  const L = UNIT.map((u, k) => add(log(sub([1, 0], over(t, CROSSES[k]))), [0, 2 * Math.PI * n[k]]));
  const plain = root(sub([1, 0], by(1 / 4, t)));
  const first = by(n[0] % 2 ? -1 : 1, plain);
  const integral = L.reduce<Point>((s, l, k) => sub(s, mul(UNIT[k], l)), [0, 0]);
  // The last line: while the first root has its old sign, a crossing of the cut from 4i changes the sign of this one.
  let [old, sign] = [true, 1];
  for (const [k] of word) {
    if (k === 0) old = !old;
    if (k === 1 && old) sign = -sign;
  }
  return [first, L[1], integral, by(sign, old ? inner(t) : root(add([1, 0], over(plain, C))))];
}
/** The square root of 1 - sqrt(1 - t/4)/sqrt(1 - i), followed on the segment from 0. */
function inner(t: Point): Point {
  let v: Point | null = null;
  for (let j = 0; j <= 200; j++) {
    const s = by(1 - (1 - j / 200) ** 2, t);
    const w = root(sub([1, 0], over(root(sub([1, 0], by(1 / 4, s))), C)));
    v = v && w[0] * v[0] + w[1] * v[1] < 0 ? by(-1, w) : w;
  }
  return v!;
}
export const same = (p: Point, q: Point) => size(sub(p, q)) < 1e-6;
