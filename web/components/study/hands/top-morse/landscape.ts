// Closed surfaces made of triangles, with a height at each corner. The heights are the numbers 0, 1, 2, …, each once.

/** For each corner its neighbours, once around. */
export type Rings = number[][];
export type Kind = "pit" | "peak" | "slope" | "pass";

/** Marked members of a ring: how many, how many pairs of neighbours, and how many separate stretches (a full ring has none that ends). */
export function marks(low: boolean[]) {
  const n = low.length;
  const members = low.filter(Boolean).length;
  const pairs = low.filter((l, i) => l && low[(i + 1) % n]).length;
  return { members, pairs, stretches: members - pairs };
}
export function kind(low: boolean[]): { kind: Kind; passes: number } {
  const { members, stretches } = marks(low);
  if (!members) return { kind: "pit", passes: 0 };
  if (members === low.length) return { kind: "peak", passes: 0 };
  return { kind: stretches > 1 ? "pass" : "slope", passes: stretches - 1 };
}
export const lower = (rings: Rings, h: number[], v: number) => rings[v].map((w) => h[w] < h[v]);

export function count(rings: Rings, h: number[]) {
  const all = rings.map((_, v) => kind(lower(rings, h, v)));
  const of = (k: Kind) => all.filter((a) => a.kind === k).length;
  return { pits: of("pit"), peaks: of("peak"), passes: all.reduce((s, a) => s + a.passes, 0) };
}
/** Corners minus edges plus triangles of all that is wet when the water has reached the k lowest corners. */
export function wet(rings: Rings, h: number[], k: number) {
  return rings.reduce((s, _, v) => {
    if (h[v] >= k) return s;
    const { members, pairs } = marks(lower(rings, h, v));
    return s + 1 - members + pairs;
  }, 0);
}
/** All triangles, each once. */
export const triangles = (rings: Rings) => rings.flatMap((ring, v) => ring.map((w, i) => [v, w, ring[(i + 1) % ring.length]]).filter(([a, b, c]) => a < b && a < c));

/** One corner changes its height with the one just above it or below it. */
export function swap(h: number[], v: number, by: 1 | -1) {
  const w = h.indexOf(h[v] + by);
  return w < 0 ? h : h.map((x, i) => (i === v ? h[w] : i === w ? h[v] : x));
}
/** Heights 0, 1, 2, … in the order of the given numbers. */
export function ranks(raw: number[]) {
  const order = raw.map((_, i) => i).sort((a, b) => raw[a] - raw[b] || a - b);
  return raw.map((_, i) => order.indexOf(i));
}
/** Other heights each time, the same for the same number. */
export function shuffled(n: number, seed: number) {
  let s = (seed * 7919 + 17) % 2147483647;
  return ranks(Array.from({ length: n }, () => (s = (s * 48271) % 2147483647)));
}

const HEX: [number, number][] = [[1, 0], [0, 1], [-1, 1], [-1, 0], [0, -1], [1, -1]];
/** The island: a six-cornered net with 19 corners, places in the plane, and the sea as the last corner, joined to the coast. */
export function island() {
  const cells: [number, number][] = [];
  for (let q = -2; q <= 2; q++) for (let r = -2; r <= 2; r++) if (Math.abs(q + r) <= 2) cells.push([q, r]);
  const at = (q: number, r: number) => cells.findIndex(([a, b]) => a === q && b === r);
  const sea = cells.length;
  const places = cells.map(([q, r]): [number, number] => [q + r / 2, (r * Math.sqrt(3)) / 2]);
  const rings: Rings = cells.map(([q, r]) => HEX.map(([a, b]) => at(q + a, r + b)).map((w) => (w < 0 ? sea : w)));
  // At the coast the sea takes the place of all that is missing.
  const once = rings.map((ring) => ring.filter((w, i) => !(w === sea && ring[(i + 5) % 6] === sea)));
  const coast = cells.map((_, i) => i).filter((i) => once[i].includes(sea));
  const turn = (i: number) => Math.atan2(places[i][1], places[i][0]);
  return { places, sea, rings: [...once, coast.sort((a, b) => turn(b) - turn(a))] };
}
/** The net of m by n squares on a ring, each cut by a diagonal. */
export function torus(m: number, n: number): Rings {
  const at = (i: number, j: number) => ((i + m) % m) * n + ((j + n) % n);
  return Array.from({ length: m * n }, (_, k) => {
    const [i, j] = [Math.floor(k / n), k % n];
    return [at(i + 1, j), at(i + 1, j + 1), at(i, j + 1), at(i - 1, j), at(i - 1, j - 1), at(i, j - 1)];
  });
}
