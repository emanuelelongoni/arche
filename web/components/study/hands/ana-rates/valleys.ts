/** Landscapes with a local minimum at 0, and the time of a whole swing in them. The thing follows x'' = -V'(x). */
export interface Valley {
  v: (x: number) => number;
  slope: (x: number) => number;
  /** All places other than 0 where the slope is 0, up to three turns for the thread. Between them the landscape only rises or only falls. */
  level: number[];
  /** V''(0). Not given where the landscape has a corner. */
  bend?: number;
}

/** V(x) = a x² / 2 + b x³ + c x⁴, the valley that the reader shapes. */
export function shaped(a: number, third: number, fourth: number): Valley {
  // What rounding has left of a 0 must not decide what happens far out.
  const [b, c] = [third, fourth].map((x) => (Math.abs(x) < 1e-12 ? 0 : x));
  // The slope is x (a + 3 b x + 4 c x²).
  const D = 9 * b * b - 16 * a * c;
  const roots = c === 0 ? (b === 0 ? [] : [-a / (3 * b)]) : D < -1e-12 ? [] : [-1, 1].map((s) => (-3 * b + s * Math.sqrt(Math.max(0, D))) / (8 * c));
  return { v: (x) => (a * x * x) / 2 + b * x ** 3 + c * x ** 4, slope: (x) => x * (a + 3 * b * x + 4 * c * x * x), level: roots.filter((x) => Math.abs(x) > 1e-9), bend: a };
}

export const SPRING: Valley = shaped(1, 0, 0);
export const THREAD: Valley = { v: (x) => 1 - Math.cos(x), slope: Math.sin, level: [-3, -2, -1, 1, 2, 3].map((k) => k * Math.PI), bend: 1 };
export const FLAT: Valley = shaped(0, 0, 0.25);
export const CORNER: Valley = { v: (x) => Math.abs(x), slope: Math.sign, level: [] };

/** Two heights or slopes that differ by less are taken as equal. */
const SAME = 1e-9;
/** Let go here at rest, the thing stays: the slope is 0. */
export const stays = (valley: Valley, a: number) => Math.abs(valley.slope(a)) < SAME;

/**
 * Where the thing goes that is let go at a > 0. It `stays`; or it turns on the other side at `turn` and comes back; or it comes
 * nearer and nearer to the level place `nears`, which is just as high; or it goes `away`: it does not swing about 0.
 * It may then leave for ever, or swing in another hollow to which a belongs.
 */
export type Course = { kind: "stays" } | { kind: "swings"; turn: number } | { kind: "nears"; place: number } | { kind: "away" };
export function course(valley: Valley, a: number): Course {
  const { v, slope, level } = valley;
  if (stays(valley, a)) return { kind: "stays" };
  if (slope(a) < 0) return { kind: "away" };
  const height = v(a);
  // Between two level places the greatest height is at an end, so only these places can hold the thing up.
  let from = 0;
  for (const c of level.filter((c) => c < a).sort((x, y) => y - x)) {
    if (Math.abs(v(c) - height) <= SAME) return { kind: "nears", place: c };
    if (v(c) > height) return c > 0 ? { kind: "away" } : { kind: "swings", turn: between(v, height, from, c) };
    if (c < 0) from = c;
  }
  // Beyond the last level place the landscape rises for ever, or it falls or stays below a bound.
  for (let to = 2 * from - 1; to > -1e9; to *= 2) if (v(to) >= height) return { kind: "swings", turn: between(v, height, from, to) };
  return { kind: "away" };
}

/** The place between `low` and `high` where the landscape has this height. */
function between(v: (x: number) => number, height: number, low: number, high: number) {
  for (let k = 0; k < 80; k++) {
    const m = (low + high) / 2;
    if (v(m) < height) low = m;
    else high = m;
  }
  return high;
}

/** The place where the thing turns, if it swings to and fro about 0. */
export function turn(valley: Valley, a: number) {
  const c = course(valley, a);
  return c.kind === "swings" ? c.turn : null;
}

/** The distances up to `far` at which the time of a swing grows beyond every bound: there the thing stays, or nears a level place. */
export function endless(valley: Valley, far: number) {
  const { v, level } = valley;
  const beyond = far * 1.01;
  const ends = [0, ...level.filter((c) => c > 0 && c < beyond).sort((x, y) => x - y), beyond];
  const found = level.filter((c) => c > 0);
  for (const c of level)
    for (let i = 1; i < ends.length; i++) {
      const [l, r] = [ends[i - 1], ends[i]];
      if ((v(l) - v(c)) * (v(r) - v(c)) < 0) found.push(v(l) < v(r) ? between(v, v(c), l, r) : between(v, v(c), r, l));
    }
  const kind = (a: number) => course(valley, a).kind;
  const cuts = found.filter((a) => a <= far + SAME && (kind(a) === "stays" || kind(a) === "nears") && (kind(a - 1e-4) === "swings" || kind(a + 1e-4) === "swings")).sort((x, y) => x - y);
  // Where two level places fall together, rounding may give one distance twice.
  return cuts.filter((a, i) => i === 0 || a - cuts[i - 1] > 1e-6);
}

/** The time of a whole swing: twice the integral of dx / √(2 (V(a) - V(x))) from one turning place to the other. */
export function period(valley: Valley, a: number) {
  const b = turn(valley, a);
  if (b === null) return null;
  const height = valley.v(a);
  const N = 4000;
  let sum = 0;
  for (let i = 0; i < N; i++) {
    const u = ((i + 0.5) / N - 0.5) * Math.PI;
    sum += Math.cos(u) / Math.sqrt(2 * (height - valley.v((a + b) / 2 + ((a - b) / 2) * Math.sin(u))));
  }
  return sum * (Math.PI / N) * (a - b);
}

/**
 * How far out one may let go, so that no narrower swing differs from 2π / √V''(0) by more than the part `eps`. Looked for on
 * the widths 0.01, 0.02, ... up to `most`. Null where there is no spring at the bottom.
 */
export function keepsTime(valley: Valley, eps: number, most: number) {
  if (!valley.bend || valley.bend <= 0) return null;
  const T = (2 * Math.PI) / Math.sqrt(valley.bend);
  let good = 0;
  for (let i = 1; i <= Math.round(most * 100); i++) {
    const p = period(valley, i / 100);
    if (p === null || Math.abs(p / T - 1) > eps) return good;
    good = i / 100;
  }
  return good;
}
