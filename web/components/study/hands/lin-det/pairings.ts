// Tables of zeros and ones: all ways to give out the tasks, and the two sums.

/** All ways: way[j] is the row (person) for column (task) j. */
export function ways(t: boolean[][]): number[][] {
  const n = t.length;
  const go = (done: number[]): number[][] => (done.length === n ? [done] : t.flatMap((r, i) => (r[done.length] && !done.includes(i) ? go([...done, i]) : [])));
  return go([]);
}
/** The sign of a permutation, by its inversions. */
export const sign = (p: number[]) => (p.reduce((s, x, i) => s + p.slice(i + 1).filter((y) => y < x).length, 0) % 2 ? -1 : 1);

// Boards of squares and dominoes. A square is a number, row by row, with W in each row.
export const W = 6;
export const H = 4;
export const row = (s: number) => Math.floor(s / W);
export const black = (s: number) => (row(s) + (s % W)) % 2 === 0;
const beside = (s: number) => [s % W ? s - 1 : -1, s % W < W - 1 ? s + 1 : -1, s - W, s + W].filter((t) => t >= 0 && t < W * H);

/** All tilings of the board. A tiling is a list of dominoes [s, t] with s < t. */
export function tilings(on: Set<number>): [number, number][][] {
  const go = (left: number[]): [number, number][][] => {
    if (!left.length) return [[]];
    const [s, ...rest] = left;
    return [s % W < W - 1 ? s + 1 : -1, s + W].filter((t) => rest.includes(t)).flatMap((t) => go(rest.filter((x) => x !== t)).map((r): [number, number][] => [[s, t], ...r]));
  };
  const all = [...on].sort((a, b) => a - b);
  return all.filter(black).length * 2 === all.length ? go(all) : [];
}
/** Whether one can go from each square to each other one, and from each square that is missing to the outside. */
export function shape(on: Set<number>) {
  const walk = (from: number[], ok: (s: number) => boolean) => {
    const seen = new Set(from);
    for (const s of seen) beside(s).filter(ok).forEach((t) => seen.add(t));
    return seen;
  };
  const first = [...on][0];
  const off = Array.from({ length: W * H }, (_, s) => s).filter((s) => !on.has(s));
  const rim = off.filter((s) => s % W === 0 || s % W === W - 1 || s < W || s >= W * (H - 1));
  return { whole: first !== undefined && walk([first], (s) => on.has(s)).size === on.size, hole: walk(rim, (s) => !on.has(s)).size < off.length };
}
type C = [number, number];
const mul = ([a, b]: C, [c, d]: C): C => [a * c - b * d, a * d + b * c];
const minus = (x: C, y: C): C => [x[0] - y[0], x[1] - y[1]];
/** The absolute value of det K, for the matrix with 1 for neighbours in a row and i for neighbours in a column. By elimination, never by the tilings. */
export function kasteleyn(on: Set<number>) {
  const all = [...on].sort((a, b) => a - b);
  const [b, w] = [all.filter(black), all.filter((s) => !black(s))];
  if (b.length !== w.length) return null;
  const K = b.map((s) => w.map((t): C => (!beside(s).includes(t) ? [0, 0] : row(s) === row(t) ? [1, 0] : [0, 1])));
  let size = 1;
  for (let j = 0; j < K.length; j++) {
    const i = K.reduce((m, r, k) => (k >= j && (m < 0 || Math.hypot(...r[j]) > Math.hypot(...K[m][j])) ? k : m), -1);
    const l = Math.hypot(...K[i][j]);
    if (l < 1e-9) return 0;
    [K[i], K[j]] = [K[j], K[i]];
    size *= l;
    const inv: C = [K[j][j][0] / l ** 2, -K[j][j][1] / l ** 2];
    for (let k = j + 1; k < K.length; k++) {
      const f = mul(K[k][j], inv);
      K[k] = K[k].map((x, c) => minus(x, mul(f, K[j][c])));
    }
  }
  return Math.round(size);
}
/** The term of one tiling in det K, with its sign: 0, 1, 2 or 3 for 1, i, -1, -i. */
export function termOf(on: Set<number>, tiling: [number, number][]) {
  const all = [...on].sort((a, b) => a - b);
  const [b, w] = [all.filter(black), all.filter((s) => !black(s))];
  const to = b.map((s) => w.indexOf(tiling.find((d) => d.includes(s))!.find((t) => t !== s)!));
  return (tiling.filter(([s, t]) => row(s) !== row(t)).length + (sign(to) < 0 ? 2 : 0)) % 4;
}
/** The domino that lies side by side with the given one and makes a block of four squares with it, if there is one. */
export const twin = (tiling: [number, number][], [s, t]: [number, number]) => {
  const step = t - s === 1 ? W : 1;
  const ok = (a: number, b: number) => step === W || row(a) === row(b);
  return tiling.find(([a, b]) => [step, -step].some((k) => a === s + k && b === t + k && ok(a, s)));
};
/** The tiling after a flip of two such dominoes. */
export function flip(tiling: [number, number][], one: [number, number], two: [number, number]): [number, number][] {
  const [p, q, r, s] = [...one, ...two].sort((a, b) => a - b);
  const flat = one[1] - one[0] === 1;
  const now: [number, number][] = flat ? [[p, r], [q, s]] : [[p, q], [r, s]];
  return [...tiling.filter((d) => d !== one && d !== two), ...now].sort((a, b) => a[0] - b[0]);
}
