// Finite graphs with the points 0, …, n − 1. A line is a pair a < b, and the lines stand in the order in which they were drawn.
import { pieces, round, upTo } from "../grp-permutations/perm.ts";

export type Graph = { n: number; l: number[][] };
export const line = (a: number, b: number) => [Math.min(a, b), Math.max(a, b)];
export const joined = (g: Graph, a: number, b: number) => g.l.some(([x, y]) => (x === a && y === b) || (x === b && y === a));
export const ring = (n: number): Graph => ({ n, l: upTo(n).map((i) => line(i, (i + 1) % n)) });
export const pairs = (n: number) => upTo(n).flatMap((b) => upTo(b).map((a) => [a, b]));
/** The complement: the lines that are missing. */
export const missing = (g: Graph): Graph => ({ n: g.n, l: pairs(g.n).filter(([a, b]) => !joined(g, a, b)) });
export const degrees = (g: Graph) => g.l.reduce((d, [a, b]) => (d[a]++, d[b]++, d), Array<number>(g.n).fill(0));
export const sorted = (d: number[]) => [...d].sort((a, b) => b - a);
/** The same drawing, whatever the order of its lines. */
export const alike = (g: Graph, h: Graph) => g.n === h.n && g.l.length === h.l.length && g.l.every(([a, b]) => joined(h, a, b));
/** Draw a line, or take it away. */
export const drawn = (g: Graph, a: number, b: number): Graph => ({ n: g.n, l: joined(g, a, b) ? g.l.filter((e) => e.join() !== line(a, b).join()) : [...g.l, line(a, b)] });
export const cut = (g: Graph, n: number): Graph => ({ n, l: g.l.filter((e) => e[1] < n) });

/** All isomorphisms from g to h, one after another. */
export function* matches(g: Graph, h: Graph): Generator<number[]> {
  if (g.n !== h.n || g.l.length !== h.l.length) return;
  const table = (x: Graph) => upTo(x.n).map((a) => upTo(x.n).map((b) => joined(x, a, b)));
  const [G, H, d, e] = [table(g), table(h), degrees(g), degrees(h)];
  const f: number[] = [];
  function* go(x: number): Generator<number[]> {
    if (x === g.n) return yield [...f];
    for (let y = 0; y < g.n; y++) {
      if (f.includes(y) || d[x] !== e[y] || f.some((z, i) => G[x][i] !== H[y][z])) continue;
      f.push(y);
      yield* go(x + 1);
      f.pop();
    }
  }
  yield* go(0);
}
export const match = (g: Graph, h: Graph): number[] | null => matches(g, h).next().value ?? null;
export function symmetries(g: Graph) {
  let k = 0;
  for (const f of matches(g, g)) if (f) k++;
  return k;
}
/** For each line of g: does p send its two ends to neighbours in h? */
export const kept = (g: Graph, h: Graph, p: number[]) => g.l.map(([a, b]) => joined(h, p[a], p[b]));

/** For each line, in the order of drawing: does it close a cycle? If not, it joins two pieces. */
export const closing = (g: Graph) => g.l.map((_, i) => pieces(g.n, g.l.slice(0, i + 1)).length === pieces(g.n, g.l.slice(0, i)).length);
/** The length of the longest of all shortest ways in a connected graph. */
export function width(g: Graph) {
  let far = 0;
  for (const o of upTo(g.n)) {
    const d = new Map([[o, 0]]);
    for (const [x, k] of d) for (const y of upTo(g.n)) if (!d.has(y) && joined(g, x, y)) d.set(y, k + 1);
    far = Math.max(far, ...d.values());
  }
  return far;
}

/** As few strokes as possible that together draw each line once: each is the list of its points. */
export function strokes(g: Graph): number[][] {
  return pieces(g.n, g.l).flatMap((p) => {
    if (p.length < 2) return [];
    const odd = p.filter((x) => degrees(g)[x] % 2);
    // As in the reading: join the odd points in pairs by new points, go round once, and cut at the new points.
    const more = upTo(odd.length / 2);
    const left = [...g.l.filter(([a]) => p.includes(a)), ...more.flatMap((i) => [[odd[2 * i], g.n + i], [odd[2 * i + 1], g.n + i]])];
    const way: number[] = [];
    const stack = [odd.length ? g.n : p[0]];
    while (stack.length) {
      const x = stack.at(-1)!;
      const i = left.findIndex((e) => e.includes(x));
      if (i < 0) way.push(stack.pop()!);
      else stack.push(left.splice(i, 1)[0].find((y) => y !== x)!);
    }
    if (!odd.length) return [way];
    const out: number[][] = [];
    for (const x of way) x >= g.n ? out.push([]) : out.at(-1)!.push(x);
    return out.filter((s) => s.length);
  });
}

/** One point after another, each with the least colour that no neighbour has so far. */
export function greedy(g: Graph, order: number[]) {
  const c = Array<number>(g.n).fill(0);
  for (const x of order) {
    let k = 1;
    while (upTo(g.n).some((y) => c[y] === k && joined(g, x, y))) k++;
    c[x] = k;
  }
  return c;
}
/** The least number of colours that keeps neighbours apart. */
export function colours(g: Graph): number {
  const fits = (q: number) => {
    const c: number[] = [];
    const go = (x: number): boolean =>
      x === g.n ||
      upTo(Math.min(q, Math.max(0, ...c) + 1)).some((i) => {
        if (c.some((k, y) => k === i + 1 && joined(g, x, y))) return false;
        c.push(i + 1);
        return go(x + 1) || (c.pop(), false);
      });
    return go(0);
  };
  let q = 0;
  while (!fits(q)) q++;
  return q;
}

/** n places on a circle, the first one at the top. */
export const circle = (n: number, x: number, y: number, r: number) =>
  upTo(n).map((i) => {
    const t = (2 * Math.PI * i) / n - Math.PI / 2;
    return [round(x + r * Math.cos(t)), round(y + r * Math.sin(t))];
  });
