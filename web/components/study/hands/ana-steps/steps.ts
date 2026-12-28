// Motions calculated in steps.

/** The factor of one step for y' = y with h = 1/n, as a fraction of whole numbers. */
const METHODS = [(n: bigint) => [n + 1n, n], (n: bigint) => [2n * n * n + 2n * n + 1n, 2n * n * n], (n: bigint) => [24n * n ** 4n + 24n * n ** 3n + 12n * n * n + 4n * n + 1n, 24n * n ** 4n]];
/**
 * Growth y' = y from 1 up to the time 1 in n steps, each value rounded to so many digits, and to the larger number if two are equally near.
 * In whole numbers, since in the machine a product may fall just below the half.
 */
export function money(method: number, n: number, digits: number) {
  const [over, under] = METHODS[method](BigInt(n));
  const unit = 10n ** BigInt(digits - 1);
  let z = unit;
  for (let k = 0; k < n; k++) z = (2n * z * over + under) / (2n * under);
  return Number(z) / Number(unit);
}

/** The rules with two old values that are exact for 1, t and t²: one for each number a, z'' = a z' + (1 - a) z + h((2 - a/2) f' - (a/2) f). */
export const otherZero = (a: number) => a - 1;
export const quiet = (a: number) => a >= 0 && a < 2;
/** The error of one step for y = t³, as a multiple of h³. */
export const oneStep = (a: number) => 2 + a / 2;
/** The echo of one error 1. */
export function echo(a: number, n: number) {
  const out = [0, 1];
  while (out.length < n) out.push(a * out[out.length - 1] + (1 - a) * out[out.length - 2]);
  return out;
}
export function moneyByRule(a: number, n: number) {
  const h = 1 / n;
  let [z, w] = [1, Math.exp(h)];
  for (let k = 2; k <= n; k++) [z, w] = [w, a * w + (1 - a) * z + h * ((2 - a / 2) * w - (a / 2) * z)];
  return w;
}

/** The hasty thermometer y' = -1000 (y - cos t), y(0) = 0. */
export const FACTOR = [(z: number) => 1 + z, (z: number) => 1 / (1 - z), (z: number) => (1 + z / 2) / (1 - z / 2)];
export function thermometer(method: number, n: number) {
  const h = 1 / n;
  const L = 1000;
  const out = [0];
  for (let k = 0; k < n; k++) {
    const [z, c, d] = [out[k], Math.cos(k * h), Math.cos((k + 1) * h)];
    out.push(method === 0 ? z - h * L * (z - c) : method === 1 ? (z + h * L * d) / (1 + h * L) : (z - (h * L * (z - c)) / 2 + (h * L * d) / 2) / (1 + (h * L) / 2));
  }
  return out;
}
export const shown = (t: number) => {
  const [a, b] = [1e6 / (1e6 + 1), 1000 / (1e6 + 1)];
  return a * Math.cos(t) + b * Math.sin(t) - a * Math.exp(-1000 * t);
};

/** One step of the swing q' = p, p' = -q: Euler, the implicit method, and the one that uses the new speed. */
export type State = [number, number];
export const SWING = [
  ([q, p]: State, h: number): State => [q + h * p, p - h * q],
  ([q, p]: State, h: number): State => [(q + h * p) / (1 + h * h), (p - h * q) / (1 + h * h)],
  ([q, p]: State, h: number): State => [q + h * (p - h * q), p - h * q],
];
export function orbit(method: number, h: number, n: number, far = 40): State[] {
  const out: State[] = [[1, 0]];
  while (out.length <= n && Math.hypot(...out[out.length - 1]) < far) out.push(SWING[method](out[out.length - 1], h));
  return out;
}

/** The nearest whole number, and the even one if two are equally near. */
const whole = (x: number) => (Math.abs(x % 1) === 0.5 ? 2 * Math.round(x / 2) : Math.round(x));
/** The swing in whole numbers: only the amounts that are added are rounded. */
/** h is a multiple of 1/20. The product is formed in whole numbers, since 1.1 * 55 is not exactly 60.5 in the machine. */
const amount = (h: number, x: number) => whole((Math.round(20 * h) * x) / 20);
export const push = ([q, p]: State, h: number): State => {
  const r = p - amount(h, q);
  return [q + amount(h, r), r];
};
export const pull = ([q, p]: State, h: number): State => {
  const o = q - amount(h, p);
  return [o, p + amount(h, o)];
};
/** The points until the start comes back, or as many as `most`. */
export function cycle(from: State, h: number, most = 20000): { points: State[]; back: boolean } {
  const points = [from];
  let at = push(from, h);
  while ((at[0] !== from[0] || at[1] !== from[1]) && points.length < most) points.push(at), (at = push(at, h));
  return { points, back: at[0] === from[0] && at[1] === from[1] };
}

/** The robot: where it stands (x is ahead, y to its left at the beginning) and the angle in which it looks. */
export type Pose = { x: number; y: number; at: number };
export const MOVES = ["drive", "turn left", "drive back", "turn right"] as const;
export const move = ({ x, y, at }: Pose, m: number, h: number): Pose => (m % 2 ? { x, y, at: at + (m === 1 ? h : -h) } : { x: x + (m ? -h : h) * Math.cos(at), y: y + (m ? -h : h) * Math.sin(at), at });
/**
 * What comes back exactly, for every size h of the moves that the slider offers: the place ahead, the place to the side, the direction.
 * The way is h times a sum of terms ± e^(ikh), one for each drive in the direction kh. Since e^(ih) is transcendental for an algebraic h
 * other than 0, the sum of the cosines or of the sines is 0 only if the terms cancel one by one, where k and −k count as one.
 */
export function exactly(moves: number[]) {
  const sum = new Map<string, number>();
  const add = (key: string, v: number) => sum.set(key, (sum.get(key) ?? 0) + v);
  let k = 0;
  for (const m of moves) {
    if (m % 2) k += m === 1 ? 1 : -1;
    else {
      add(`x${Math.abs(k)}`, m ? -1 : 1);
      add(`y${Math.abs(k)}`, (m ? -1 : 1) * Math.sign(k));
    }
  }
  const none = (c: string) => [...sum].every(([key, v]) => !key.startsWith(c) || v === 0);
  return { x: none("x"), y: none("y"), at: k === 0 };
}
/** Whether the second half of the list takes the first half back, the last move first. */
export const undone = (moves: number[]) => moves.length > 0 && moves.length % 2 === 0 && moves.every((m, i) => moves[moves.length - 1 - i] === (m + 2) % 4);
export const drive = (moves: number[], h: number): Pose[] => moves.reduce((all, m) => [...all, move(all[all.length - 1], m, h)], [{ x: 0, y: 0, at: 0 }]);
