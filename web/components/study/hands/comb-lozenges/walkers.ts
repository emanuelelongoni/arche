/** Lozenges in the hexagon with the sides a, b, c, in the coordinates (t, x) of the atom comb.lozenges.hexagon: t counts columns, x counts upwards. */

export type Sides = [number, number, number];
type Point = [number, number];
/** Kind 0 has an upright short diagonal, 1 one that falls to the right, 2 one that rises. */
export type Lozenge = { kind: 0 | 1 | 2; at: Point; corners: Point[] };

/** For each of the three pairs of opposite sides, the product of the two distances of a point, in rows of the grid. */
export const products = ([a, b, c]: Sides, [t, x]: Point): Sides => [t * (a + b - t), x * (a + c - x), (b + x - t) * (c + t - x)];

/** cos of the angle opposite to the side √u[i] of the triangle, cut off where there is none. */
const cosine = (u: Sides, i: number) => {
  const [v, w] = [u[(i + 1) % 3], u[(i + 2) % 3]];
  return Math.min(1, Math.max(-1, (v + w - u[i]) / (2 * Math.sqrt(v * w))));
};
/** The proportions of the three kinds near a point with these products: the angles of the triangle, as parts of two right angles. */
export const shares = (u: Sides) => [0, 1, 2].map((i) => Math.acos(cosine(u, i)) / Math.PI) as Sides;

/** Positive exactly if there is a triangle with the sides √u. */
export const slack = ([u, v, w]: Sides) => 2 * (u * v + v * w + w * u) - u * u - v * v - w * w;

/** Points of the curve slack = 0. It is an ellipse around the middle of the hexagon, and on each ray slack is p − q s². */
export function curve(s: Sides, n = 90): Point[] {
  const [t, x] = [(s[0] + s[1]) / 2, (s[0] + s[2]) / 2];
  const p = slack(products(s, [t, x]));
  return Array.from({ length: n }, (_, i) => {
    const [dt, dx] = [Math.cos((2 * Math.PI * i) / n), Math.sin((2 * Math.PI * i) / n)];
    const r = Math.sqrt(p / (p - slack(products(s, [t + dt, x + dx]))));
    return [t + r * dt, x + r * dx];
  });
}

/** A small generator of random numbers from a seed, so that server and page draw the same tiling. */
function dice(seed: number) {
  let s = seed >>> 0;
  return () => {
    s = (s + 0x6d2b79f5) >>> 0;
    let z = Math.imul(s ^ (s >>> 15), s | 1);
    z ^= z + Math.imul(z ^ (z >>> 7), z | 61);
    return ((z ^ (z >>> 14)) >>> 0) / 4294967296;
  };
}

/** The c walkers of a tiling, as w[t][i], drawn so that every tiling has the same chance (coupling from the past, Propp and Wilson 1996). */
export function draw([a, b, c]: Sides, seed: number): number[][] {
  const lines = Array.from({ length: a + b + 1 }, (_, t) => t);
  const row = (f: (t: number) => number) => lines.map((t) => Array.from({ length: c }, (_, i) => i + f(t)));
  // One round lets each walker choose again on each line, between the places that the others leave. The same coin serves both families.
  const round = (w: number[][], coins: Uint8Array) => {
    let k = 0;
    for (let t = 1; t < a + b; t++)
      for (let i = 0; i < c; i++) {
        const low = Math.max(w[t - 1][i], w[t + 1][i] - 1, i ? w[t][i - 1] + 1 : 0);
        const high = Math.min(w[t - 1][i] + 1, w[t + 1][i], i < c - 1 ? w[t][i + 1] - 1 : Infinity);
        w[t][i] = coins[k++] ? high : low;
      }
  };
  for (let k = 0; ; k++) {
    const low = row((t) => Math.max(0, t - b));
    const high = row((t) => Math.min(a, t));
    for (let j = k; j >= 0; j--) {
      const toss = dice(seed * 64 + j);
      for (let i = 0; i < 2 ** j; i++) {
        const coins = Uint8Array.from({ length: (a + b - 1) * c }, () => (toss() < 0.5 ? 0 : 1));
        round(low, coins);
        round(high, coins);
      }
    }
    if (low.every((r, t) => r.every((v, i) => v === high[t][i]))) return low;
  }
}

/** All lozenges of a tiling: one for each step of a walker, and an upright one where nobody is. */
export function lozenges([a, b, c]: Sides, w: number[][]): Lozenge[] {
  const all: Lozenge[] = [];
  for (let t = 0; t < a + b; t++)
    w[t].forEach((x, i) => {
      const y = w[t + 1][i];
      const corners: Point[] = [[t, x], [t + 1, y], [t + 1, y + 1], [t, x + 1]];
      all.push({ kind: y > x ? 1 : 2, at: [t + 0.5, (x + y + 1) / 2], corners });
    });
  for (let t = 1; t < a + b; t++)
    for (let x = Math.max(0, t - b); x < c + Math.min(a, t); x++)
      if (!w[t].includes(x)) all.push({ kind: 0, at: [t, x + 0.5], corners: [[t, x], [t + 1, x + 1], [t, x + 1], [t - 1, x]] });
  return all;
}

/** How many tilings there are (MacMahon). */
export function howMany([a, b, c]: Sides): bigint {
  let [n, d] = [1n, 1n];
  for (let i = 1; i <= a; i++) for (let j = 1; j <= b; j++) [n, d] = [n * BigInt(i + j + c - 1), d * BigInt(i + j - 1)];
  return n / d;
}

/** Outside of the curve or on it: how many lozenges there are, and how many of them are of the kind that wins there. Inside: how many of each kind. */
export function census(s: Sides, all: Lozenge[]) {
  const inside: Sides = [0, 0, 0];
  let [outside, fit] = [0, 0];
  for (const z of all) {
    const u = products(s, z.at);
    if (slack(u) > 0) inside[z.kind]++;
    else {
      outside++;
      if (u[z.kind] === Math.max(...u)) fit++;
    }
  }
  return { inside, outside, fit };
}
