/** Walks on finitely many places: chances, meetings, shuffles and maps. */
export type V = readonly number[];
export type M = readonly V[];

/** Chance that can be repeated: the same seed gives the same numbers between 0 and 1. */
export function chance(seed: number) {
  let a = (seed * 2654435761) >>> 0;
  return () => {
    a = (a + 0x6d2b79f5) >>> 0;
    let t = Math.imul(a ^ (a >>> 15), 1 | a);
    t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
    return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
  };
}
export const upto = (r: () => number, n: number) => Math.floor(r() * n);

/** One step of the chances. */
export const step = (p: M, mu: V): number[] => p.map((_, y) => mu.reduce((s, m, x) => s + m * p[x][y], 0));
export const point = (n: number, x: number): number[] => Array.from({ length: n }, (_, i) => (i === x ? 1 : 0));
export const after = (p: M, mu: V, t: number): number[] => { let v = [...mu]; for (let i = 0; i < t; i++) v = step(p, v); return v; };
export const distance = (a: V, b: V) => a.reduce((s, x, i) => s + Math.abs(x - b[i]), 0) / 2;
/** Each neighbour with the same chance; a place without a way out stays. */
export const walk = (next: readonly V[]): number[][] => next.map((to, x) => (to.length ? next.map((_, y) => to.filter((z) => z === y).length / to.length) : point(next.length, x)));
/** The distribution that stays, if one can get from everywhere to everywhere. */
export function stays(p: M): number[] {
  let v: number[] = p.map(() => 1 / p.length);
  for (let i = 0; i < 6000; i++) { const w = step(p, v); v = v.map((x, j) => (x + w[j]) / 2); }
  return v;
}

/** The places of a walker on a row of numbers, who goes on by the number at each place. */
export function path(row: V, start: number): number[] {
  const out = [start];
  while (out.at(-1)! + row[out.at(-1)!] < row.length) out.push(out.at(-1)! + row[out.at(-1)!]);
  return out;
}

const JUMPS = { knight: [[1, 2], [2, 1], [2, -1], [1, -2], [-1, -2], [-2, -1], [-2, 1], [-1, 2]], king: [[1, 0], [1, 1], [0, 1], [-1, 1], [-1, 0], [-1, -1], [0, -1], [1, -1]] } as const;
/** From each square of the chessboard the squares of the next move. */
export const board = (piece: keyof typeof JUMPS): number[][] =>
  Array.from({ length: 64 }, (_, s) => JUMPS[piece].map(([a, b]) => [(s % 8) + a, Math.floor(s / 8) + b]).filter(([x, y]) => x >= 0 && x < 8 && y >= 0 && y < 8).map(([x, y]) => 8 * y + x));

/** The last place that a fair walk on a ring with n places visits, from 0, and the number of steps. */
export function last(n: number, r: () => number): [number, number] {
  const seen = new Set([0]);
  let x = 0, t = 0;
  while (seen.size < n) { x = (x + (r() < 0.5 ? 1 : n - 1)) % n; t++; seen.add(x); }
  return [x, t];
}

/** Average times to a goal, by solving the equations; null if the goal cannot be reached from some place that one can come to. */
export function times(p: M, goal: number): (number | null)[] {
  const n = p.length, can = p.map((_, x) => x === goal);
  for (let k = 0; k < n; k++) p.forEach((row, x) => { if (row.some((v, y) => v > 0 && can[y])) can[x] = true; });
  const at = can.flatMap((c, x) => (c && x !== goal ? [x] : []));
  const a = at.map((x) => [...at.map((y) => (x === y ? 1 : 0) - p[x][y]), 1]);
  for (let i = 0; i < at.length; i++) {
    const j = a.slice(i).reduce((b, r, k) => (Math.abs(r[i]) > Math.abs(a[b][i]) ? k + i : b), i);
    [a[i], a[j]] = [a[j], a[i]];
    a.forEach((r, k) => { if (k !== i) { const f = r[i] / a[i][i]; r.forEach((_, l) => (r[l] -= f * a[i][l])); } });
  }
  return p.map((_, x) => (x === goal ? 0 : can[x] ? a[at.indexOf(x)][at.length] / a[at.indexOf(x)][at.indexOf(x)] : null));
}

/** The exact distance from a random order after 0, 1, …, last moves "top card to any place" with n cards. The reversed moves put k cards that have been touched in any order on top. */
export function shuffled(n: number, end: number): number[] {
  let p = [1, ...Array<number>(n).fill(0)];
  return Array.from({ length: end + 1 }, () => {
    let r = 0, inv = 1, d = 0;
    for (let l = 0; l <= n; l++) {
      r = (l ? r / l : 0) + p[n - l];
      inv = l ? inv / l : 1;
      if (l) d += (1 - (l < n ? 1 / (l + 1) : 0)) * Math.max(r - inv, 0);
    }
    p = p.map((q, m) => (q * m) / n + (m ? (p[m - 1] * (n - m + 1)) / n : 0));
    return d;
  });
}

/** The chances on a ring after t steps of a fair walk from 0. */
export const ring = (n: number, t: number) => after(Array.from({ length: n }, (_, x) => Array.from({ length: n }, (_, y) => ((y - x + n) % n === 1 ? 0.5 : 0) + ((x - y + n) % n === 1 ? 0.5 : 0))), point(n, 0), t);

/** One instruction for a colouring of a square grid: the cell gets the colour unless a neighbour has it. */
export function paint(g: number[], side: number, cell: number, colour: number) {
  const x = cell % side, y = Math.floor(cell / side);
  if ((x && g[cell - 1] === colour) || (x < side - 1 && g[cell + 1] === colour) || (y && g[cell - side] === colour) || (y < side - 1 && g[cell + side] === colour)) return;
  g[cell] = colour;
}
/** How many pairs of neighbouring cells have the same colour. */
export const clashes = (g: V, side: number) => g.reduce((s, c, i) => s + (i % side < side - 1 && g[i + 1] === c ? 1 : 0) + (i + side < g.length && g[i + side] === c ? 1 : 0), 0);
