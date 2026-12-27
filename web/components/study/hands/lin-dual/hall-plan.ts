import { FF, kernel, mod, solve } from "../lin-shared/exact.ts";
import type { Net } from "../lin-spaces/network.ts";

const F2 = FF(2);
/** The entry at (i, j) is 1 if the button j switches the lamp i: its own lamp and all neighbours. */
export const buttons = ({ n, edges }: Net) => Array.from({ length: n }, (_, i) => Array.from({ length: n }, (_, j) => (i === j || edges.some((e) => e.includes(i) && e.includes(j)) ? 1 : 0)));
export const after = (net: Net, plan: number[]) => buttons(net).map((r) => mod(r.reduce<number>((s, a, j) => s + a * plan[j], 0), 2));
const count = (x: number[]) => x.filter(Boolean).length;
/** A plan with as few buttons as possible, or lamps of which every button switches an even number, while an odd number of them is to be lit. */
export function plan(net: Net, goal: number[]): { x: number[]; witness?: undefined } | { x?: undefined; witness: number[] } {
  const A = buttons(net);
  const { x, witness } = solve(F2, A, goal);
  if (!x) return { witness };
  let all = [x];
  for (const k of kernel(F2, A)) all = all.flatMap((o) => [o, o.map((v, i) => F2.add(v, k[i]))]);
  return { x: all.reduce((a, b) => (count(b) < count(a) ? b : a)) };
}
const upTo = (n: number) => Array.from({ length: n }, (_, i) => i);
export const SQUARE: Net = { n: 9, edges: upTo(9).flatMap((i) => [...(i % 3 < 2 ? [[i, i + 1]] : []), ...(i < 6 ? [[i, i + 3]] : [])] as [number, number][]) };
export const HALLS: { name: string; net: Net }[] = [
  { name: "four in a row", net: { n: 4, edges: [[0, 1], [1, 2], [2, 3]] } },
  { name: "a ring of five", net: { n: 5, edges: [[0, 1], [1, 2], [2, 3], [3, 4], [0, 4]] } },
  { name: "a ring of six", net: { n: 6, edges: [[0, 1], [1, 2], [2, 3], [3, 4], [4, 5], [0, 5]] } },
  { name: "a star", net: { n: 6, edges: [[0, 1], [0, 2], [0, 3], [0, 4], [0, 5]] } },
];
