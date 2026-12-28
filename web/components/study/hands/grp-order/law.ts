// The law A ∩ (B ∨ C) = (A ∩ B) ∨ (A ∩ C), tested for all subgroups of a small group.

import { subgroups, type Group } from "../grp-foundations/groups.ts";
import { join, meet } from "../grp-foundations/lattice.ts";

export const holds = (g: Group, a: number[], b: number[], c: number[]) => String(meet(a, join(g, b, c))) === String(join(g, meet(a, b), meet(a, c)));
export function law(g: Group) {
  const s = subgroups(g);
  const good = s.reduce((n, a) => n + s.reduce((m, b) => m + s.filter((c) => holds(g, a, b, c)).length, 0), 0);
  return { good, all: s.length ** 3 };
}
