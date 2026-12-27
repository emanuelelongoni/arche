import { D4, D6, Q8, S3, S4, A4, all, at, clock, generated, inverse, leftCosets, meet, rightCosets, size, subgroups, upTo, type Group } from "./groups.ts";
import { MAPS, TRIPLES } from "../grp-products/builds.ts";

// One point chosen in every left coset of a subgroup.

export interface Setting {
  g: Group;
  h: number[];
  /** How the choice is offered, and the points at the beginning. */
  name: string;
  points: number[];
}
const by = (g: Group, names: string) => names.split(",").map((n) => at(g, n));
const make = (g: Group, name: string, gens: string, points: string): Setting => ({ g, name, h: generated(g, by(g, gens)), points: by(g, points) });
export const SETTINGS: Record<string, Setting> = {
  z12: make(clock(12), "{0, 4, 8} in the clock with 12 hours", "4", "0,1,2,3"),
  z8: make(clock(8), "{0, 4} in the clock with 8 hours", "4", "0,1,2,3"),
  z6: make(clock(6), "{0, 2, 4} in the clock with 6 hours", "2", "0,1"),
  z4: make(clock(4), "{0, 2} in the clock with 4 hours", "2", "0,1"),
  s3: make(S3, "{e, (1 2)} in S₃", "(1 2)", "e,(1 3),(1 3 2)"),
  a3: make(S3, "the cycles in S₃", "(1 2 3)", "e,(1 2)"),
  d4: make(D4, "the turns of a square", "r", "e,sr"),
  d4z: make(D4, "{e, r²} in the square", "r²", "e,r,s,sr"),
  d4s: make(D4, "{e, s} in the square", "s", "e,r,r²,r³"),
  d6: make(D6, "the turns of a hexagon", "r", "e,s"),
  q8: make(Q8, "{±1, ±i} in Q₈", "i", "1,j"),
  q8z: make(Q8, "{1, −1} in Q₈", "−1", "1,i,j,k"),
  v4: make(A4, "V in A₄", "(1 2)(3 4),(1 3)(2 4)", "e,(1 2 3),(1 2 4)"),
  v4s: make(S4, "V in S₄", "(1 2)(3 4),(1 3)(2 4)", "e,(1 2),(1 3),(1 4),(1 2 3),(1 2 4)"),
  z10: make(clock(10), "the even positions of a dial with 10", "2", "0,3"),
  maps: { g: MAPS, name: "the shifts among the maps az + b modulo 7", h: upTo(7), points: [0, 8, 14] },
  h27: { g: TRIPLES, name: "the triples 00c modulo 3", h: [0, 1, 2], points: upTo(9).map((i) => 3 * i) },
};
/** The error of the choice s at two cosets, given by their points: the f in H with s(x)s(y) = f · s(xy). For a normal H. */
export function slip(s: Setting, points: number[], a: number, b: number): [number, number] {
  const p = s.g.t[a][b];
  const [t] = named(s, points, p);
  return [s.g.t[p][inverse(s.g, t)], t];
}

export const cosetsOf = ({ g, h }: Setting) => leftCosets(g, h);
/** The point t and the h with x = th. */
export function named(s: Setting, points: number[], x: number): [number, number] {
  const t = points.find((t) => s.h.includes(s.g.t[inverse(s.g, t)][x]))!;
  return [t, s.g.t[inverse(s.g, t)][x]];
}
/** The products of two points that are no points. */
export const carried = (s: Setting, points: number[]) => points.flatMap((a) => points.map((b) => [a, b] as [number, number])).filter(([a, b]) => !points.includes(s.g.t[a][b]));
/** The subgroups that contain one point of each coset. */
export const complements = ({ g, h }: Setting) => subgroups(g).filter((u) => u.length * h.length === size(g) && meet(u, h).length === 1);
/** Whether the points also lie one in each right coset. */
export const bothSides = ({ g, h }: Setting, points: number[]) => rightCosets(g, h).every((c) => meet(c, points).length === 1);
/** All ways to choose the points. */
export const choices = (s: Setting) => cosetsOf(s).reduce<number[][]>((lists, c) => lists.flatMap((l) => c.map((x) => [...l, x])), [[]]);
export const change = (s: Setting, points: number[], x: number) => cosetsOf(s).map((c) => (c.includes(x) ? x : points.find((p) => c.includes(p))!));
export const isNormalIn = ({ g, h }: Setting) => all(g).every((a) => h.every((x) => h.includes(g.t[g.t[a][x]][inverse(g, a)])));
