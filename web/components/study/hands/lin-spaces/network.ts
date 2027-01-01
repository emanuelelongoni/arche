import { FF, QQ, q, solve, type Q } from "../lin-shared/exact.ts";

/** Lamps and what connects them: each connection changes the two lamps at its ends. */
export type Net = { n: number; edges: [number, number][] };
const incidence = <T,>({ n, edges }: Net, one: T, zero: T) => Array.from({ length: n }, (_, i) => edges.map((e) => (e.includes(i) ? one : zero)));

/** How to reach a state with 0 or 1 at each lamp, or a witness that nobody can. Switches calculate with 0 and 1 only, dials with fractions. */
export function reach(net: Net, goal: number[], dials: boolean): { x: Q[]; witness?: undefined } | { x?: undefined; witness: Q[] } {
  const way = dials ? solve(QQ, incidence(net, q(1), q(0)), goal.map((g) => q(g))) : solve(FF(2), incidence(net, 1, 0), goal);
  if (way.x) return { x: way.x.map((v) => (typeof v === "number" ? q(v) : v)) };
  // A witness may speak of several pieces of the network at once. One piece is enough, and there it has only the values 1 and -1.
  const y = way.witness.map((v) => (typeof v === "number" ? v : v[0] / v[1]));
  for (let from = 0; from < net.n; from++) {
    const piece = new Set([from]);
    for (const a of piece) for (const e of net.edges) if (e.includes(a)) e.forEach((b) => piece.add(b));
    const part = y.map((v, i) => (piece.has(i) ? Math.sign(v) : 0));
    const s = part.reduce((t, v, i) => t + v * goal[i], 0);
    if (dials ? s : s % 2) return { witness: part.map((v) => q(v)) };
  }
  throw new Error("a witness that sees nothing");
}
/** The state after the connections were used so often. */
export const state = ({ n, edges }: Net, x: Q[], dials: boolean) =>
  Array.from({ length: n }, (_, i) => {
    const v = edges.reduce((s, e, k) => (e.includes(i) ? QQ.add(s, x[k]) : s), q(0));
    return dials ? v : q(v[0] % 2);
  });
export const NETS: { name: string; net: Net }[] = [
  { name: "a triangle", net: { n: 3, edges: [[0, 1], [1, 2], [0, 2]] } },
  { name: "a square", net: { n: 4, edges: [[0, 1], [1, 2], [2, 3], [0, 3]] } },
  { name: "a ring of five", net: { n: 5, edges: [[0, 1], [1, 2], [2, 3], [3, 4], [0, 4]] } },
  { name: "two pieces", net: { n: 5, edges: [[0, 1], [1, 2], [0, 2], [3, 4]] } },
];
/** The connection between two lamps is put in, or taken away. */
export const join = (net: Net, a: number, b: number): Net => {
  const has = net.edges.some(([x, y]) => x === a && y === b);
  return { n: net.n, edges: has ? net.edges.filter(([x, y]) => x !== a || y !== b) : [...net.edges, [a, b]] };
};
