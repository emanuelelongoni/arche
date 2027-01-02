/** won[a][b]: from the pair of a and b the thing a is taken. */
export type Votes = boolean[][];

export const empty = (n: number): Votes => Array.from({ length: n }, () => Array(n).fill(false));

/** Everybody is taken against those that come later. */
export const ladder = (n: number): Votes => empty(n).map((r, a) => r.map((_, b) => a < b));

export const turn = (w: Votes, a: number, b: number): Votes => w.map((r, i) => r.map((x, j) => ((i === a && j === b) || (i === b && j === a) ? !x : x)));

export const counts = (w: Votes) => w.map((r) => r.filter(Boolean).length);

/** The rule for four things: who is taken, and who had the most votes. */
export function rule(w: Votes): { most: number[]; taken: number } {
  const c = counts(w);
  const most = c.flatMap((v, i) => (v === Math.max(...c) ? [i] : []));
  const taken = most.length === 1 ? most[0] : most.length === 2 ? (w[most[0]][most[1]] ? most[0] : most[1]) : c.findIndex((_, i) => !most.includes(i));
  return { most, taken };
}

/** All renamings that respect the vote. */
export function symmetries(w: Votes): number[][] {
  const n = w.length;
  const found: number[][] = [];
  const grow = (p: number[]) => {
    const k = p.length;
    if (k === n) return void found.push(p);
    for (let x = 0; x < n; x++) if (!p.includes(x) && p.every((y, i) => w[i][k] === w[y][x])) grow([...p, x]);
  };
  grow([]);
  return found;
}

/** Who stays in place under every renaming that respects the vote. */
export const fixed = (w: Votes) => {
  const all = symmetries(w);
  return w.map((_, i) => all.every((p) => p[i] === i));
};
