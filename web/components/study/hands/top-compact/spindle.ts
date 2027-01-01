/** Seven points of the plane with eleven pairs at distance 1: two pairs of triangles with the common corner A, turned against each other so that D and D′ have the distance 1. */
export type P = [number, number];
export const NAMES = ["A", "B", "C", "D", "B′", "C′", "D′"];
const turn = ([x, y]: P, t: number): P => [x * Math.cos(t) - y * Math.sin(t), x * Math.sin(t) + y * Math.cos(t)];
const half = Math.asin(1 / (2 * Math.sqrt(3)));
const [w, h] = [Math.sqrt(3) / 2, 1 / 2];
const pair: P[] = [[w, -h], [w, h], [2 * w, 0]];
export const POINTS: P[] = [[0, 0], ...pair.map((p) => turn(p, -half)), ...pair.map((p) => turn(p, half))];
export const EDGES: [number, number][] = [[0, 1], [0, 2], [1, 2], [1, 3], [2, 3], [0, 4], [0, 5], [4, 5], [4, 6], [5, 6], [3, 6]];
/** The edges whose ends have the same colour. */
export const clashes = (c: number[]) => EDGES.filter(([a, b]) => c[a] === c[b]);
