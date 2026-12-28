// An order, as a graph: what is directly above and below each thing, and how high it stands. No imports from the server.
import type { Tie } from "./types";

export interface Order {
  /** For each thing, what is directly below it, with the index of the tie. */
  down: [to: number, tie: number][][];
  up: [to: number, tie: number][][];
  /** The length of the longest chain below. */
  height: number[];
  /** The length of the longest chain above. */
  depth: number[];
}

/** The longest chain along `next`. In a circle, which only the links of illumination have and only small ones, the way back counts for nothing. */
function longest(next: Order["down"]): number[] {
  const far = new Array<number>(next.length).fill(-1);
  const open = new Set<number>();
  const go = (i: number): number => {
    if (far[i] >= 0) return far[i];
    if (open.has(i)) return -1;
    open.add(i);
    let most = 0;
    for (const [j] of next[i]) most = Math.max(most, go(j) + 1);
    open.delete(i);
    return (far[i] = most);
  };
  for (let i = 0; i < next.length; i++) go(i);
  return far;
}

export function orderOf(n: number, ties: Tie[]): Order {
  const down: Order["down"] = Array.from({ length: n }, () => []);
  const up: Order["up"] = Array.from({ length: n }, () => []);
  ties.forEach(([a, b], t) => (down[a].push([b, t]), up[b].push([a, t])));
  return { down, up, height: longest(down), depth: longest(up) };
}

/** Everything that can be reached from `from` along `next`, without `from` itself unless a circle leads back. */
export function reach(next: Order["down"], from: number): Set<number> {
  const found = new Set<number>();
  const left = [from];
  while (left.length) for (const [j] of next[left.pop()!]) if (!found.has(j)) found.add(j), left.push(j);
  return found;
}

/** The way to some goals: they and everything beneath them, without what is known and what is beneath that. From the bottom up. */
export function wayTo(o: Order, goals: Iterable<number>, known: Iterable<number>): number[] {
  const have = new Set<number>();
  for (const k of known) for (const i of [k, ...reach(o.down, k)]) have.add(i);
  const way = new Set<number>();
  for (const g of goals) for (const i of [g, ...reach(o.down, g)]) if (!have.has(i)) way.add(i);
  return [...way].sort((a, b) => o.height[a] - o.height[b] || a - b);
}

/** Leaves out every tie that a longer way already gives. The ties must not close a circle. */
export function covers(needs: Set<number>[]): number[][] {
  return needs.map((all) => [...all].filter((a) => ![...all].some((b) => b !== a && needs[b].has(a))));
}

/** The things in pieces that hang together, the largest first. */
export function pieces(n: number, ties: Tie[]): number[][] {
  const root = Array.from({ length: n }, (_, i) => i);
  const find = (i: number): number => (root[i] === i ? i : (root[i] = find(root[i])));
  for (const [a, b] of ties) root[find(a)] = find(b);
  return [...Map.groupBy(root.keys(), find).values()].sort((a, b) => b.length - a.length);
}
