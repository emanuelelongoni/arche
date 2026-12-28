/** Earth: a free fall gets faster by so many metres per second in each second. */
export const G = 9.8;

/** log cosh x, also for a large x. */
const lnCosh = (x: number) => x + Math.log1p(Math.exp(-2 * x)) - Math.LN2;

export interface Fall {
  name: string;
  /** The way after the time t, and the velocity. */
  s: (t: number) => number;
  v: (t: number) => number;
}
/** The push of the second one is 5 metres per second. The last one never gets faster than 1 metre per second. */
export const FALLS: Fall[] = [
  { name: "a stone", s: (t) => (G / 2) * t * t, v: (t) => G * t },
  { name: "a stone thrown down", s: (t) => (G / 2) * t * t + 5 * t, v: (t) => G * t + 5 },
  { name: "if the way were 4.9 t³", s: (t) => (G / 2) * t ** 3, v: (t) => 1.5 * G * t * t },
  { name: "a paper case in air", s: (t) => lnCosh(G * t) / G, v: (t) => Math.tanh(G * t) },
];
/** How far the thing has fallen, the time h after a lift with its velocity at the time t has passed it, as seen from the lift. */
export const fromLift = (f: Fall, t: number, h: number) => f.s(t + h) - f.s(t) - h * f.v(t);

/** Motions with one number of the reader's own: an exponent, or a time that hides in the motion. */
export const MOTIONS: { name: string; s: (t: number, k: number) => number; range: [number, number] }[] = [
  { name: "a power of t", s: (t, p) => t ** p, range: [0.5, 3.5] },
  { name: "a push and a fall", s: (t, k) => t * t + k * t, range: [0.25, 4] },
  { name: "a fall in air", s: (t, k) => lnCosh(t / k), range: [0.25, 4] },
];

/** The ways in the first rounds of a film. */
export const ROUNDS: { name: string; whole: (n: number, x: number) => number }[] = [
  { name: "the same amount more each time", whole: (n, x) => n + (x * n * (n - 1)) / 2 },
  { name: "twice as much each time", whole: (n) => 2 ** n - 1 },
  { name: "the whole way n³", whole: (n) => n ** 3 },
  { name: "a paper case in air", whole: (n) => lnCosh(n) / lnCosh(1) },
];
/** The first four rounds, if k old ones are joined to one, in terms of the first. */
export const joined = (whole: (n: number) => number, k: number) => [1, 2, 3, 4].map((n) => (whole(n * k) - whole((n - 1) * k)) / whole(k));
