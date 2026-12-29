/** Lengths, weights and random choices behind the tools on averages. */

/** Numbers between 0 and 1 that depend on a seed only. */
export function chance(seed: number) {
  let s = (seed * 2654435761) >>> 0 || 1;
  return () => {
    s ^= s << 13;
    s >>>= 0;
    s ^= s >>> 17;
    s ^= s << 5;
    s >>>= 0;
    return s / 4294967296;
  };
}

/** The length of a piece of the dust after n cuts. In round n + 1 it loses 4^-(n+1) in its middle. */
export const piece = (n: number) => (1 + 2 ** -n) / 2 ** (n + 1);
const gap = (n: number) => 4 ** -(n + 1);
/** How much dust lies between 0 and t. */
export function dustTo(t: number) {
  if (t <= 0) return 0;
  if (t >= 1) return 0.5;
  let [from, sum] = [0, 0];
  for (let n = 0; n < 40; n++) {
    const half = piece(n + 1);
    if (t <= from + half) continue;
    sum += 2 ** -(n + 2);
    from += half + gap(n);
    if (t <= from) return sum;
  }
  return sum;
}
export const share = (x: number, r: number) => (dustTo(x + r) - dustTo(x - r)) / (2 * r);
/** The left end of the dust that one reaches by going right (1) or left (0) in each round. */
export const grain = (right: (n: number) => boolean) => Array.from({ length: 45 }, (_, n) => (right(n) ? piece(n + 1) + gap(n) : 0)).reduce((a, b) => a + b, 0);
export const GRAINS = [grain((n) => n % 2 === 0), 5 / 8];
/** The pieces that are seen between a and b. What is shorter than `fine` is not cut any more. */
export function pieces(a: number, b: number, fine: number, from = 0, n = 0): [number, number][] {
  const w = piece(n);
  if (from + w < a || from > b) return [];
  if (w < fine || n > 44) return [[from, from + w]];
  return [...pieces(a, b, fine, from, n + 1), ...pieces(a, b, fine, from + piece(n + 1) + gap(n), n + 1)];
}

export interface Disc {
  x: number;
  y: number;
  r: number;
}
export function discs(seed: number, n = 16): Disc[] {
  const u = chance(seed + 11);
  return Array.from({ length: n }, () => {
    const r = 14 + 40 * u() ** 1.6;
    return { x: 100 + 270 * u(), y: 100 + 270 * u(), r };
  });
}
export const meet = (a: Disc, b: Disc) => Math.hypot(a.x - b.x, a.y - b.y) < a.r + b.r;
/** After k choices of the largest disc that is left: for each disc the number of its choice, or of the choice that threw it away, or -1. */
export function choose(all: Disc[], k: number) {
  const by = all.map(() => -1);
  const taken: number[] = [];
  while (taken.length < k && by.includes(-1)) {
    const next = all.reduce((best, d, i) => (by[i] < 0 && (best < 0 || d.r > all[best].r) ? i : best), -1);
    all.forEach((d, i) => by[i] < 0 && meet(d, all[next]) && (by[i] = taken.length));
    taken.push(next);
  }
  return { by, taken };
}

/** The logarithms with the base 2 of the ratio of the two coins, throw by throw. */
export function ratios(seed: number, n: number, p: number, bent: boolean) {
  const u = chance(seed + 5);
  const out = [0];
  let heads = 0;
  for (let i = 0; i < n; i++) {
    const head = u() < (bent ? p : 0.5);
    heads += head ? 1 : 0;
    out.push(out[i] + Math.log2(2 * (head ? p : 1 - p)));
  }
  return { path: out, heads };
}

/** The height of the staircase at k / 3^d, from the digits. */
export function digits(k: number, d: number) {
  return Array.from({ length: d }, (_, i) => Math.floor(k / 3 ** (d - 1 - i)) % 3);
}
export function height(three: number[]) {
  const one = three.indexOf(1);
  const two = (one < 0 ? three : three.slice(0, one + 1)).map((v) => (v ? 1 : 0));
  return { two, at: two.reduce((s: number, v, i) => s + v / 2 ** (i + 1), 0) };
}
/** The staircase after n rounds, as the corners of a path. */
export function corners(n: number): [number, number][] {
  if (!n) return [[0, 0], [1, 1]];
  const c = corners(n - 1);
  return [...c.map(([x, y]): [number, number] => [x / 3, y / 2]), ...c.map(([x, y]): [number, number] => [(x + 2) / 3, (y + 1) / 2])];
}

const soft = (t: number) => (t <= 0 ? 0 : t >= 1 ? 1 : t * t * (3 - 2 * t));
/** An increasing function from 0 to 1 with two steep places and a small one. */
export const climb = (x: number) => 0.2 * x + 0.4 * soft((x - 0.18) / 0.1) + 0.1 * soft((x - 0.5) / 0.06) + 0.3 * soft((x - 0.66) / 0.14);
/** Where the light comes from the right along lines with the slope c: the intervals of points in the shade. */
export function shade(f: (x: number) => number, c: number, n = 2000): [number, number][] {
  const out: [number, number][] = [];
  let [top, at] = [-Infinity, 1];
  let end: number | null = null;
  for (let i = n; i >= 0; i--) {
    const v = f(i / n) - c * (i / n);
    if (v >= top - 1e-12) {
      if (end !== null) out.unshift([(i + 1) / n, end]);
      end = null;
      [top, at] = [Math.max(v, top), i / n];
    } else if (end === null) end = at;
  }
  if (end !== null) out.unshift([0, end]);
  return out;
}

/** The area of the image of a square with the corner (x, y) and the side s under (x, y) -> e^x (cos y, sin y). */
export const image = (x: number, s: number) => (s / 2) * (Math.exp(2 * (x + s)) - Math.exp(2 * x));
