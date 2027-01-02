/** Eight equal parts of one round are the times, 0 to 7 are the frequencies. Tiles have the area 1. */
export const TIMES = 8;

/** A tile: 2^k frequencies from `low` on, and `wide` = 8/2^k parts of the round from `from` on. */
export type Tile = { k: number; from: number; wide: number; low: number; high: number };
/** A tile, and those of its columns at which the line runs through its upper half. */
export type Used = Tile & { at: number[] };

const inside = (a: number, b: number, c: number, d: number) => a >= c && b <= d;
/** s ≤ u: the time of s lies in that of u, and the frequencies of u lie among those of s. */
export const under = (s: Tile, u: Tile) => inside(s.from, s.from + s.wide, u.from, u.from + u.wide) && inside(u.low, u.high, s.low, s.high);

/** The tiles that serve the line: at some time of the tile the line lies in its upper half. */
export function serving(line: number[]): Used[] {
  const out: Used[] = [];
  for (let k = 3; k >= 1; k--) {
    const [tall, wide] = [2 ** k, TIMES / 2 ** k];
    for (let from = 0; from < TIMES; from += wide)
      for (let low = 0; low < TIMES; low += tall) {
        const at = Array.from({ length: wide }, (_, i) => from + i).filter((x) => line[x] >= low + tall / 2 && line[x] < low + tall);
        if (at.length) out.push({ k, from, wide, low, high: low + tall, at });
      }
  }
  return out;
}

/** The serving tiles that lie under no other one. Every serving tile lies under at least one of them. */
export const tops = (all: Used[]) => all.filter((s) => !all.some((u) => u !== s && under(s, u)));

/** The total length of some tiles in time, where the round has the length 1. */
export const length = (all: Tile[]) => all.reduce((sum, t) => sum + t.wide, 0) / TIMES;

/** The lengths of the pieces that make up the frequencies below n. */
export const pieces = (n: number) => [4, 2, 1].filter((p) => n & p);
