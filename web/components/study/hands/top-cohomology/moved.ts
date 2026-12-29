// A walk on the finer net, its image if each new corner is pushed to the last corner of its simplex and all is cut again, and what lies between.
import { around } from "../top-simplicial/net.ts";
import { cut, type Net } from "../top-simplicial/cut.ts";

const hexagon: Net = {
  // Corner 0 in the middle. The numbers are the order of the corners.
  corners: [[230, 200], [390, 200], [310, 61.44], [150, 61.44], [70, 200], [150, 338.56], [310, 338.56]].map((at, i) => ({ at: at as [number, number], of: [i] })),
  triangles: [1, 2, 3, 4, 5, 6].map((i) => [0, i, (i % 6) + 1]),
};
/** Six old triangles around corner 0, each cut into six. */
export const NET = cut(hexagon);
export const OLD = hexagon;
const near = NET.corners.map(() => new Set<number>());
for (const t of NET.triangles) for (const x of t) for (const y of t) if (x !== y) near[x].add(y);
export const neighbours = (x: number) => [...near[x]].sort((p, q) => p - q);
/** The last corner of the old simplex in which the corner is the centre. */
export const last = (x: number) => NET.corners[x].of.at(-1)!;
const middle = (p: number, q: number) => NET.corners.findIndex(({ of }) => of.length === 2 && of.includes(p) && of.includes(q));
/** Where a step goes if it is pushed and then cut: nowhere, or along both halves of an old edge. */
export const image = (x: number, y: number) => (last(x) === last(y) ? [last(x)] : [last(x), middle(last(x), last(y)), last(y)]);
/** The whole walk after the push and the cut. */
export const moved = (walk: readonly number[]) => walk.slice(1).reduce((all, y, i) => [...all, ...image(walk[i], y).slice(1)], [last(walk[0])]);

/** The small triangles between a walk and its image, with the threads at both ends, and how often each is needed. Down is plus on the picture, hence the sign. */
export function between(walk: readonly number[]) {
  const line = [...walk, ...moved(walk).reverse()].map((i) => NET.corners[i].at);
  return NET.triangles.map((t) => {
    const c = t.map((i) => NET.corners[i].at);
    return -around(line, [(c[0][0] + c[1][0] + c[2][0]) / 3, (c[0][1] + c[1][1] + c[2][1]) / 3]) || 0;
  });
}
