// Two ways up a mountain, straight between the places 0, 1, 2, 3, and all pairs of places at the same height.

export type Pair = [s: number, t: number];
export const at = (way: number[], s: number) => {
  const i = Math.min(Math.floor(s), way.length - 2);
  return way[i] + (way[i + 1] - way[i]) * (s - i);
};
const key = ([s, t]: Pair) => `${Math.round(s * 1e6)},${Math.round(t * 1e6)}`;

/** In each cell of the square the pairs at the same height form one straight piece, or nothing. No piece of a way may be level. */
export function roads(f: number[], g: number[]): [Pair, Pair][] {
  const out: [Pair, Pair][] = [];
  for (let i = 0; i + 1 < f.length; i++)
    for (let j = 0; j + 1 < g.length; j++) {
      const lo = Math.max(Math.min(f[i], f[i + 1]), Math.min(g[j], g[j + 1]));
      const hi = Math.min(Math.max(f[i], f[i + 1]), Math.max(g[j], g[j + 1]));
      if (hi - lo < 1e-9) continue;
      const pair = (h: number): Pair => [i + (h - f[i]) / (f[i + 1] - f[i]), j + (h - g[j]) / (g[j + 1] - g[j])];
      out.push([pair(lo), pair(hi)]);
    }
  return out;
}

/** The walk from the feet to the summit: along unused roads until one can go no further. */
export function walk(f: number[], g: number[]): Pair[] {
  const left = roads(f, g);
  const way: Pair[] = [[0, 0]];
  for (;;) {
    const here = key(way[way.length - 1]);
    const next = left.findIndex(([a, b]) => key(a) === here || key(b) === here);
    if (next < 0) return way;
    const [[a, b]] = left.splice(next, 1);
    way.push(key(a) === here ? b : a);
  }
}

/** Where one is after a part of the walk, from 0 to 1, measured by the heights climbed and descended. */
export function along(way: Pair[], f: number[], part: number): Pair {
  const climbs = way.slice(1).map((p, i) => Math.abs(at(f, p[0]) - at(f, way[i][0])));
  let rest = part * climbs.reduce((a, b) => a + b, 0);
  for (let i = 0; i < climbs.length; i++) {
    if (rest <= climbs[i]) {
      const u = rest / climbs[i];
      return [way[i][0] + (way[i + 1][0] - way[i][0]) * u, way[i][1] + (way[i + 1][1] - way[i][1]) * u];
    }
    rest -= climbs[i];
  }
  return way[way.length - 1];
}

/** How often each climber turns round. */
export const turns = (way: Pair[]) =>
  [0, 1].map((c) => {
    const signs = way.slice(1).map((p, i) => Math.sign(p[c] - way[i][c]));
    return signs.slice(1).filter((s, i) => s !== signs[i]).length;
  });
