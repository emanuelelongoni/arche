// The mathematics behind the tools in the readings on numbers as sets.
export const upTo = (n: number) => Array.from({ length: n }, (_, i) => i);
export const gcd = (a: number, b: number): number => (b ? gcd(b, a % b) : a);

/* ── A town: six houses with signs, and perhaps a road 6 → 7 → 8 → … that goes on without end ──────────── */
export const HOUSES = 6;
export interface Town {
  /** Where the signs of the houses 0 to 5 point. */
  next: number[];
  road: boolean;
}
export const sign = ({ next }: Town, x: number) => next[x] ?? x + 1;
/** Where the postman has been before a house comes for the second time, and where it was before (-1 if none ever does). */
export function journey(t: Town) {
  const way = [0];
  for (;;) {
    const x = sign(t, way.at(-1)!);
    if (way.includes(x)) return { way, back: way.indexOf(x) };
    if (x >= HOUSES) return { way, back: -1 };
    way.push(x);
  }
}
/** What stands in the way of the three postulates. */
export function faults(t: Town) {
  const { way, back } = journey(t);
  return {
    home: upTo(HOUSES).filter((x) => t.next[x] === 0),
    meet: upTo(HOUSES + 1).flatMap((y) => {
      const from = upTo(HOUSES).filter((x) => t.next[x] === y);
      return from.length > 1 ? [{ to: y, from }] : [];
    }),
    left: upTo(HOUSES).filter((x) => !way.includes(x)),
    /** The endless road is there, and nobody comes to it. */
    lost: t.road && back >= 0,
  };
}
export const ORDERS = [
  { name: "always twice as much", g: (y: number) => 2 * y },
  { name: "always the opposite", g: (y: number) => -y },
  { name: "always the same", g: (y: number) => y },
];
/** What is written on the doors, each number once, and the first door with a quarrel. */
export function carried(t: Town, g: (y: number) => number) {
  const { way, back } = journey(t);
  const written = way.slice(1).reduce((o, _, i) => [...o, g(o[i])], [1]);
  const now = g(written.at(-1)!);
  return { way, written, quarrel: back >= 0 && now !== written[back] ? { house: way[back], old: written[back], now } : null };
}

/* ── Shuffles: a list p sends i to p[i] ──────────────────────────────────────────────────────────────── */
export type Shuffle = number[];
/** First p, then q. */
export const then = (p: Shuffle, q: Shuffle) => p.map((x) => q[x]);
export const times = (p: Shuffle, n: number): Shuffle => (n ? then(times(p, n - 1), p) : upTo(p.length));
export const same = (p: number[], q: number[]) => p.every((x, i) => x === q[i]);
const all = (rest: number[]): Shuffle[] => (rest.length ? rest.flatMap((x) => all(rest.filter((y) => y !== x)).map((p) => [x, ...p])) : [[]]);
/** One shuffle of which both are repetitions, with the two numbers, or null. The first of the two is tried first. */
export function common(a: Shuffle, b: Shuffle) {
  for (const c of [a, b, ...all(upTo(a.length))]) {
    const at = (p: Shuffle) => [1, 2, 3, 4, 0].find((i) => same(times(c, i), p));
    const [i, j] = [at(a), at(b)];
    if (i !== undefined && j !== undefined) return { c, i, j };
  }
  return null;
}

/* ── Stamps for a and for b ──────────────────────────────────────────────────────────────────────────── */
export const payable = (n: number, a: number, b: number) => upTo(Math.floor(n / b) + 1).some((k) => (n - k * b) % a === 0);
/** The first amount from which on everything can be paid, or -1. */
export function fromHere(a: number, b: number) {
  if (gcd(a, b) > 1) return -1;
  for (let n = 0, row = 0; ; n++) {
    row = payable(n, a, b) ? row + 1 : 0;
    // Once a amounts in a row can be paid, a stamp for a gives all the others.
    if (row === a) return n - a + 1;
  }
}

/* ── Integers as pairs ───────────────────────────────────────────────────────────────────────────────── */
export type Pair = [number, number];
export const value = ([m, n]: Pair) => m - n;
export const RULES: { name: string; make: (x: Pair, y: Pair) => Pair }[] = [
  { name: "the sum", make: ([m, n], [p, q]) => [m + p, n + q] },
  { name: "the product", make: ([m, n], [p, q]) => [m * p + n * q, m * q + n * p] },
  { name: "place by place", make: ([m, n], [p, q]) => [m * p, n * q] },
];
export const further = ([m, n]: Pair): Pair => [m + 1, n + 1];
/** A pair of the same class that spoils the rule, for the first or the second factor. */
export function spoils(rule: number, x: Pair, y: Pair) {
  const { make } = RULES[rule];
  const v = value(make(x, y));
  if (value(make(further(x), y)) !== v) return { first: true, other: further(x), v: value(make(further(x), y)) };
  if (value(make(x, further(y))) !== v) return { first: false, other: further(y), v: value(make(x, further(y))) };
  return null;
}

/* ── Lists that settle, or do not ────────────────────────────────────────────────────────────────────── */
const isqrt = (n: bigint) => {
  let x = n;
  for (let y = (x + 1n) / 2n; y < x; y = (x + n / x) / 2n) x = y;
  return x;
};
/** `tail(N)` is the least number that no difference of two members from N on exceeds; `met` tells if some difference is as large as that. */
export const LISTS: { at: (n: number) => number; tail: (N: number) => number; met: boolean }[] = [
  { at: (n) => 1 - 10 ** -n, tail: (N) => 10 ** -N, met: false },
  { at: (n) => Number(isqrt(2n * 100n ** BigInt(Math.min(n - 1, 14)))) / 10 ** Math.min(n - 1, 14), tail: (N) => Math.SQRT2 - LISTS[1].at(N), met: false },
  { at: (n) => (-1) ** n / n, tail: (N) => 1 / N + 1 / (N + 1), met: true },
  { at: (n) => upTo(n).reduce((s, i) => s + 1 / (i + 1), 0), tail: () => Infinity, met: false },
  { at: (n) => n % 2, tail: () => 1, met: true },
];
/** The first place from which on any two members differ by less than 1/e, or 0. */
export function settled(list: number, e: number) {
  const { tail, met } = LISTS[list];
  if (tail(1) === tail(9)) return 0;
  for (let N = 1; ; N++) if (met ? tail(N) * e < 1 - 1e-12 : tail(N) * e <= 1 + 1e-12) return N;
}

/* ── The numbers a + b√2 ─────────────────────────────────────────────────────────────────────────────── */
/** The sign of a + b√2 for integers, without rounding. */
export function side(a: number, b: number) {
  if (Math.sign(a) * Math.sign(b) >= 0) return Math.sign(a) || Math.sign(b);
  return Math.sign(a) * Math.sign(a * a - 2 * b * b);
}
const root = (n: number) => (n >= 0 && Math.round(Math.sqrt(n)) ** 2 === n ? Math.round(Math.sqrt(n)) : -1);
/** Integers c and d with (c + d√2)² = a + b√2, or null. If fractions c and d do it, they are integers. */
export function rootOf(a: number, b: number): Pair | null {
  // c² + 2d² = a and 2cd = b. So c² is one of (a ± r)/2, where r² = a² - 2b².
  const r = root(a * a - 2 * b * b);
  if (r < 0) return null;
  for (const s of [r, -r]) {
    const c = root((a + s) / 2);
    if (c > 0 && Number.isInteger(b / (2 * c))) return [c, b / (2 * c)];
    if (c === 0 && b === 0 && root(a / 2) >= 0) return [0, root(a / 2)];
  }
  return null;
}
