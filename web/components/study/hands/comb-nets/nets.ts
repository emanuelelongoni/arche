/** Tiles that slide on a net of at most seven places. Places are 0, 1, 2, …; a net is a list of lines between them. */

export type Line = [number, number];
/** tiles[s] is the tile on the place s, and -1 is the hole. */
export type Tiles = number[];

export const key = (a: number, b: number) => (a < b ? `${a}-${b}` : `${b}-${a}`);

export function neighbours(n: number, lines: Line[]): number[][] {
  const near: number[][] = Array.from({ length: n }, () => []);
  for (const [a, b] of lines) {
    near[a].push(b);
    near[b].push(a);
  }
  return near;
}

/** Each place has its own tile, the one with its number, and `hole` has none. */
export const fresh = (n: number, hole: number): Tiles => Array.from({ length: n }, (_, i) => (i === hole ? -1 : i));

/** The tile on `from` goes into the hole. */
export function slide(tiles: Tiles, from: number): Tiles {
  const next = [...tiles];
  next[tiles.indexOf(-1)] = tiles[from];
  next[from] = -1;
  return next;
}

/** The hole goes along a walk, which begins where the hole is. */
export const along = (tiles: Tiles, walk: number[]): Tiles => walk.slice(1).reduce(slide, tiles);

/** Where each tile has gone, as cycles of places: a tile from one place of a cycle now lies on the next one. */
export function cycles(before: Tiles, after: Tiles): number[][] {
  const to = before.map((t) => (t < 0 ? -1 : after.indexOf(t)));
  const seen = new Set<number>();
  const all: number[][] = [];
  before.forEach((t, s) => {
    if (t < 0 || seen.has(s) || to[s] === s) return;
    const c = [];
    for (let x = s; !seen.has(x); x = to[x]) {
      seen.add(x);
      c.push(x);
    }
    all.push(c);
  });
  return all;
}

/** The steps after which these cycles are back: the least common multiple of their lengths. */
export function order(c: number[][]) {
  const gcd = (a: number, b: number): number => (b ? gcd(b, a % b) : a);
  return c.reduce((m, { length }) => (m * length) / gcd(m, length), 1);
}

export function connected(n: number, lines: Line[], without = -1) {
  const near = neighbours(n, lines);
  const first = without === 0 ? 1 : 0;
  const seen = new Set([first]);
  for (const s of seen) for (const t of near[s]) if (t !== without) seen.add(t);
  return seen.size === n - (without < 0 ? 0 : 1);
}

/** The places without which the net falls apart. */
export const gates = (n: number, lines: Line[]) => (n < 3 ? [] : Array.from({ length: n }, (_, v) => v).filter((v) => !connected(n, lines, v)));

export function twoColours(n: number, lines: Line[]) {
  const near = neighbours(n, lines);
  const colour: number[] = Array(n).fill(-1);
  for (let a = 0; a < n; a++) {
    if (colour[a] >= 0) continue;
    colour[a] = 0;
    const next = [a];
    for (const s of next)
      for (const t of near[s]) {
        if (colour[t] === colour[s]) return null;
        if (colour[t] < 0) {
          colour[t] = 1 - colour[s];
          next.push(t);
        }
      }
  }
  return colour;
}

export const isRing = (n: number, lines: Line[]) => n >= 3 && connected(n, lines) && neighbours(n, lines).every((x) => x.length === 2);

/** Two places with three lines each, joined by three ways with 1, 2 and 2 places on them. */
export function isException(n: number, lines: Line[]) {
  if (n !== 7 || lines.length !== 8 || !connected(n, lines)) return false;
  const near = neighbours(n, lines);
  const hubs = near.flatMap((x, i) => (x.length === 3 ? [i] : []));
  if (hubs.length !== 2 || near.some((x) => x.length !== 2 && x.length !== 3)) return false;
  const [x, y] = hubs;
  const ways = near[x].map((first) => {
    let [from, at, inner] = [x, first, 0];
    while (at !== x && at !== y) {
      [from, at] = [at, near[at].find((t) => t !== from)!];
      inner++;
    }
    return at === y ? inner : -1;
  });
  return ways.sort().join() === "1,2,2";
}

const factorial = (n: number): number => (n < 2 ? 1 : n * factorial(n - 1));

/** The number of orders of the tiles that can be reached, with the hole back in its place, and the number of classes. Every position is visited, so it holds for any net. */
export function reach(n: number, lines: Line[]) {
  const near = neighbours(n, lines);
  const code = (t: Tiles) => t.reduce((c, x) => c * 8 + x + 1, 0);
  const start = fresh(n, 0);
  const seen = new Set([code(start)]);
  let level = [start];
  let home = 1;
  while (level.length) {
    const next: Tiles[] = [];
    for (const t of level)
      for (const from of near[t.indexOf(-1)]) {
        const u = slide(t, from);
        const c = code(u);
        if (seen.has(c)) continue;
        seen.add(c);
        if (u[0] < 0) home++;
        next.push(u);
      }
    level = next;
  }
  return { orders: home, classes: factorial(n - 1) / home };
}

/** Two hubs, x = 0 and y = 1, and three ways between them with so many places. */
export function theta(a: number, b: number, c: number) {
  const n = 2 + a + b + c;
  const ways: number[][] = [];
  let next = 2;
  for (const k of [a, b, c]) {
    ways.push([0, ...Array.from({ length: k }, () => next++), 1]);
  }
  const lines = ways.flatMap((w) => w.slice(1).map((t, i): Line => [w[i], t]));
  /** To y on the way i and back on the way j. */
  const round = (i: number, j: number) => [...ways[i], ...[...ways[j]].reverse().slice(1)];
  return { n, ways, lines, round };
}
