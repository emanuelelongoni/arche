/** Finite groups of mirrors in space: words, rooms, and a picture of the sphere on flat paper. */
export type V = [number, number, number];
export type M = [V, V, V];

export const dot = (a: V, b: V) => a[0] * b[0] + a[1] * b[1] + a[2] * b[2];
const plus = (a: V, b: V, t = 1): V => [a[0] + t * b[0], a[1] + t * b[1], a[2] + t * b[2]];
export const cross = (a: V, b: V): V => [a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0]];
export const unit = (a: V): V => {
  const l = Math.sqrt(dot(a, a));
  return [a[0] / l, a[1] / l, a[2] / l];
};
export const mirror = (x: V, root: V): V => plus(x, root, -2 * dot(x, root));

export interface Group {
  /** Unit normals of the walls of the first room, pointing into it. */
  walls: V[];
  /** Corner i lies on all walls except wall i. */
  corners: V[];
  middle: V;
  /** The point of the sphere that is drawn in the middle of the paper. */
  centre: V;
}

const group = (walls: V[], centre: (c: V[]) => V): Group => {
  const w = walls.map(unit);
  const corners = [0, 1, 2].map((i) => {
    const c = unit(cross(w[(i + 1) % 3], w[(i + 2) % 3]));
    return dot(c, w[i]) > 0 ? c : (c.map((x) => -x) as V);
  });
  // The middle has the same distance from all three walls.
  const sum = [0, 1, 2].reduce<V>((s, i) => plus(s, corners[i], 1 / dot(corners[i], w[i])), [0, 0, 0]);
  return { walls: w, corners, middle: unit(sum), centre: unit(centre(corners)) };
};

export const TETRA = group([[0, 1, -1], [1, -1, 0], [0, 1, 1]], (c) => c[0]);
export const CUBE = group([[1, -1, 0], [0, 1, -1], [0, 0, 1]], (c) => c[0]);
/** Two mirrors at 60 degrees that stand upright, and a floor. */
export const UPRIGHT = group([[0, 1, 0], [Math.sqrt(3), -1, 0], [0, 0, 1]], (c) => c[2]);

/** The place of x after the reflections of a word: the last letter acts first. */
export const act = (g: Group, word: string, x: V): V => [...word].reduceRight((y, c) => mirror(y, g.walls[Number(c) - 1]), x);

const same = (a: V, b: V) => dot(plus(a, b, -1), plus(a, b, -1)) < 1e-9;

export interface Room { word: string; middle: V }
/** All rooms, each with a shortest word, in the order of their distance from the first. */
export function rooms(g: Group): Room[] {
  const all: Room[] = [{ word: "", middle: g.middle }];
  for (let i = 0; i < all.length; i++)
    for (const c of "123") {
      const middle = act(g, all[i].word + c, g.middle);
      if (!all.some((r) => same(r.middle, middle))) all.push({ word: all[i].word + c, middle });
    }
  return all;
}

/** One normal for each mirror, on the side of the first room. */
export function mirrors(g: Group): V[] {
  const out: V[] = [];
  for (const r of rooms(g))
    for (const w of g.walls) {
      const v = act(g, r.word, w);
      const n = dot(v, g.middle) > 0 ? v : (v.map((x) => -x) as V);
      if (!out.some((o) => same(o, n))) out.push(n);
    }
  return out;
}

/** The mirror that each letter of the word crosses. */
export const crossed = (g: Group, word: string): V[] =>
  [...word].map((c, i) => {
    const v = act(g, word.slice(0, i), g.walls[Number(c) - 1]);
    return dot(v, g.middle) > 0 ? v : (v.map((x) => -x) as V);
  });

/** The first two letters that cross the same mirror, with the places as near to each other as possible. */
export function twice(g: Group, word: string): [number, number] | null {
  const m = crossed(g, word);
  let best: [number, number] | null = null;
  for (let j = 1; j < m.length; j++) for (let i = 0; i < j; i++) if (same(m[i], m[j]) && (!best || j - i < best[1] - best[0])) best = [i, j];
  return best;
}
export const fold = (word: string, [i, j]: [number, number]) => word.slice(0, i) + word.slice(i + 1, j) + word.slice(j + 1);

/** The number of mirrors between the first room and the room of the word. */
export const length = (g: Group, word: string) => mirrors(g).filter((m) => dot(m, act(g, word, g.middle)) < 0).length;
/** The same for any two places. */
export const between = (g: Group, a: V, b: V) => mirrors(g).filter((m) => dot(m, a) * dot(m, b) < 0).length;

/** How often the word must be repeated until nothing has moved. */
export function order(g: Group, word: string) {
  let k = 1;
  for (let w = word; !same(act(g, w, g.middle), g.middle); w += word) k++;
  return k;
}

/** The sphere on paper: seen from the point opposite to the centre. The equator has radius 1. */
export function paper(g: Group, centre = g.centre) {
  const e = unit(plus(g.middle, centre, -dot(g.middle, centre)));
  const f = cross(centre, e);
  return (x: V): [number, number] => {
    const d = 1 + dot(x, centre);
    return [dot(x, e) / Math.max(d, 1e-4), -dot(x, f) / Math.max(d, 1e-4)];
  };
}
/** Points on the shortest way from a to b on the sphere. */
export const way = (a: V, b: V, n = 14): V[] => Array.from({ length: n + 1 }, (_, i) => unit(plus([a[0] * (n - i), a[1] * (n - i), a[2] * (n - i)], b, i)));
