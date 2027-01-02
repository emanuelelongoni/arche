// Products of two elements of order 2.
import { type Group, centraliser, elements, mul, order } from "../grp-shared/groups.ts";

export const involutions = (g: Group) => elements(g).filter((x) => x && mul(g, x, x) === 0);
/** The pairs (x, y) of elements of order 2 with xy = z. */
export const pairsFor = (g: Group, z: number) => {
  const all = involutions(g);
  return all.map((x): [number, number] => [x, mul(g, x, z)]).filter(([, y]) => all.includes(y));
};
/** What the theorem says about t: m, the number of its conjugates, and the smallest index of a centraliser of an element other than e. */
export const known = (g: Group, t: number) => {
  const m = centraliser(g, t).length;
  const c = Math.max(...elements(g).slice(1).map((z) => centraliser(g, z).length));
  return { m, n: order(g) / m, index: order(g) / c, g: elements(g).slice(1).find((z) => centraliser(g, z).length === c)! };
};
