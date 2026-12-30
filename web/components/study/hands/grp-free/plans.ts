import { inverse, reduce } from "./words.ts";

/** An arrow of a plan: it leads from one point to another and reads a letter. `bend` is only for the drawing. */
export type Arrow = { from: number; to: number; x: string; bend: number };
export type Plan = { name: string; points: [number, number][]; arrows: Arrow[]; tree: number[]; first?: number; says?: string };
const arrow = (from: number, to: number, x: string, bend: number): Arrow => ({ from, to, x, bend });

export const PLANS: Plan[] = [
  { name: "Even and odd", says: "Point 1 is “even” and point 2 is “odd”.", points: [[70, 150], [230, 150]], tree: [0], arrows: [arrow(0, 1, "a", 26), arrow(1, 0, "a", 26), arrow(0, 1, "b", 88), arrow(1, 0, "b", 88)] },
  { name: "Three points", points: [[62, 150], [150, 150], [238, 150]], tree: [], arrows: [arrow(0, 0, "a", 180), arrow(1, 2, "a", 34), arrow(2, 1, "a", 34), arrow(0, 1, "b", 34), arrow(1, 0, "b", 34), arrow(2, 2, "b", 0)] },
  { name: "Remainders by three", first: 0, says: "The letters a and b add one to the remainder, and after 2 comes 0. Their inverses take one away.", points: [[150, 62], [66, 208], [234, 208]], tree: [], arrows: [arrow(0, 1, "a", -14), arrow(1, 2, "a", -14), arrow(2, 0, "a", -14), arrow(0, 1, "b", 40), arrow(1, 2, "b", 40), arrow(2, 0, "b", 40)] },
];

/** The words t of the points that can be reached from the point 0 along the chosen arrows. */
export const ways = (p: Plan, tree: number[]): (string | undefined)[] => {
  const t: (string | undefined)[] = p.points.map((_, i) => (i ? undefined : ""));
  for (let again = true; again; ) {
    again = false;
    for (const k of tree) {
      const { from, to, x } = p.arrows[k];
      if (t[from] !== undefined && t[to] === undefined) [t[to], again] = [reduce(t[from] + x), true];
      if (t[to] !== undefined && t[from] === undefined) [t[from], again] = [reduce(t[to] + x.toUpperCase()), true];
    }
  }
  return t;
};
/** Would the arrow k, together with the chosen ones, close a ring? */
export const rings = (p: Plan, tree: number[], k: number) => {
  const group = p.points.map((_, i) => i);
  const top = (i: number): number => (group[i] === i ? i : top(group[i]));
  for (const j of tree) group[top(p.arrows[j].from)] = top(p.arrows[j].to);
  return top(p.arrows[k].from) === top(p.arrows[k].to);
};
export const spans = (p: Plan, tree: number[]) => tree.length === p.points.length - 1 && ways(p, tree).every((t) => t !== undefined);
/** The generator of an arrow outside a spanning tree, as it is written: way there, letter, way back. */
export const generator = (p: Plan, tree: number[], k: number) => {
  const t = ways(p, tree);
  const { from, to, x } = p.arrows[k];
  return [t[from]!, x, inverse(t[to]!)];
};
/** One step from a point along the letter c: the arrow, and the point where one arrives. */
export const step = (p: Plan, at: number, c: string) => {
  const x = c.toLowerCase();
  const k = p.arrows.findIndex((a) => a.x === x && (c === x ? a.from : a.to) === at);
  return { k, forwards: c === x, to: c === x ? p.arrows[k].to : p.arrows[k].from };
};
/** Walk a word from the point 0. Which arrows does it use, and where does it end? */
export const walk = (p: Plan, w: string) => {
  let at = 0;
  const steps = [...w].map((c) => {
    const s = step(p, at, c);
    at = s.to;
    return s;
  });
  return { steps, at };
};
