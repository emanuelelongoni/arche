/** Closed surfaces made of triangles, with a height at each corner. */
export interface World {
  name: string;
  /** Where the corners are drawn, in a square grid; the sea has no place there. */
  at: ([number, number] | null)[];
  faces: [number, number, number][];
  height: number[];
}
export const N = 6;
export type Kind = "pit" | "pass" | "peak" | "plain";

/** Numbers between 0 and 1 that depend on a seed only. */
function chance(seed: number) {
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
/** Heights from a few round bumps and a little noise, turned into the numbers 1, 2, 3, ... so that no two are equal. */
function heights(count: number, seed: number, dist: (i: number, x: number, y: number) => number) {
  const r = chance(seed + 7);
  const bumps = Array.from({ length: 5 }, (_, i) => ({ x: r() * N, y: r() * N, s: i < 3 ? 1 : -0.8, w: 0.8 + r() }));
  const raw = Array.from({ length: count }, (_, i) => bumps.reduce((h, b) => h + b.s * Math.exp(-((dist(i, b.x, b.y) / b.w) ** 2)), 0.12 * r()));
  const order = raw.map((_, i) => i).sort((a, b) => raw[a] - raw[b]);
  const h = Array<number>(count).fill(0);
  order.forEach((v, i) => (h[v] = i + 1));
  return h;
}
const id = (i: number, j: number) => i * N + j;
const spot = (k: number): [number, number] => [Math.floor(k / N), k % N];

/** An island: a square of corners, and the sea as one corner more, joined to the whole beach. */
export function island(seed: number): World {
  const faces: World["faces"] = [];
  for (let i = 0; i < N - 1; i++)
    for (let j = 0; j < N - 1; j++) faces.push([id(i, j), id(i + 1, j), id(i + 1, j + 1)], [id(i, j), id(i, j + 1), id(i + 1, j + 1)]);
  const beach = [...Array.from({ length: N - 1 }, (_, i) => id(i, 0)), ...Array.from({ length: N - 1 }, (_, j) => id(N - 1, j)), ...Array.from({ length: N - 1 }, (_, i) => id(N - 1 - i, N - 1)), ...Array.from({ length: N - 1 }, (_, j) => id(0, N - 1 - j))];
  const sea = N * N;
  beach.forEach((v, i) => faces.push([v, beach[(i + 1) % beach.length], sea]));
  const h = heights(N * N, seed, (i, x, y) => Math.hypot(spot(i)[0] - x, spot(i)[1] - y));
  return { name: "an island", at: [...h.map((_, k) => spot(k)), null], faces, height: [...h.map((v) => v + 1), 1] };
}
/** A ring: what leaves the square on one side comes in again on the other. */
export function ring(seed: number): World {
  const faces: World["faces"] = [];
  const m = (v: number) => (v + N) % N;
  for (let i = 0; i < N; i++)
    for (let j = 0; j < N; j++) faces.push([id(i, j), id(m(i + 1), j), id(m(i + 1), m(j + 1))], [id(i, j), id(i, m(j + 1)), id(m(i + 1), m(j + 1))]);
  const near = (a: number, b: number) => Math.min(Math.abs(a - b), N - Math.abs(a - b));
  const h = heights(N * N, seed, (i, x, y) => Math.hypot(near(spot(i)[0], x), near(spot(i)[1], y)));
  return { name: "a ring", at: h.map((_, k) => spot(k)), faces, height: h };
}
export function edges(faces: World["faces"]): [number, number][] {
  const seen = new Map<string, [number, number]>();
  for (const f of faces)
    for (const [a, b] of [[f[0], f[1]], [f[1], f[2]], [f[0], f[2]]]) seen.set(a < b ? `${a} ${b}` : `${b} ${a}`, a < b ? [a, b] : [b, a]);
  return [...seen.values()];
}
/** The neighbours of a corner in their order around it. */
export function around(faces: World["faces"], v: number): number[] {
  const pairs = faces.filter((f) => f.includes(v)).map((f) => f.filter((w) => w !== v));
  const out = [pairs[0][0], pairs[0][1]];
  while (out.length < pairs.length) {
    const [last, before] = [out[out.length - 1], out[out.length - 2]];
    out.push(pairs.find((p) => p.includes(last) && !p.includes(before))!.find((w) => w !== last)!);
  }
  return out;
}
/** How many pieces the marked places form on a ring. All marked, or none, gives 0. */
export const pieces = (low: boolean[]) => low.filter((v, i) => v && !low[(i + 1) % low.length]).length;
export function change(low: boolean[]) {
  return low.every(Boolean) || !low.some(Boolean) ? 1 : 1 - pieces(low);
}
export function kind(low: boolean[]): Kind {
  return !low.some(Boolean) ? "pit" : low.every(Boolean) ? "peak" : pieces(low) > 1 ? "pass" : "plain";
}
export const lower = (w: World, v: number) => around(w.faces, v).map((u) => w.height[u] < w.height[v]);
/** Corners, edges and triangles below the water, once the k lowest corners are flooded. */
export function flooded(w: World, k: number): [number, number, number] {
  const wet = (v: number) => w.height[v] <= k;
  return [w.height.filter((h) => h <= k).length, edges(w.faces).filter((e) => e.every(wet)).length, w.faces.filter((f) => f.every(wet)).length];
}
