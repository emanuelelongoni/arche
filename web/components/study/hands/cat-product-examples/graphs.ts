// Directed graphs with the points 0, 1, 2 and at most one edge from each point to each; an edge is 3 · start + end.
export type Graph = number[];
export const ends = (e: number) => [Math.floor(e / 3), e % 3];
/** The edges of the product, from a pair of points (x, x') to a pair (y, y'). */
export const product = (G: Graph, H: Graph) => G.flatMap((e) => H.map((f) => ({ from: [ends(e)[0], ends(f)[0]], to: [ends(e)[1], ends(f)[1]] })));
/** The two edges of an edge of the product that stays in one place in one direction. */
export const upright = (p: { from: number[]; to: number[] }) => (p.from[0] === p.to[0]) !== (p.from[1] === p.to[1]);
