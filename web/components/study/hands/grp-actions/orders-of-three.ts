import { type Group, elements, symmetric } from "../grp-shared/groups.ts";

/** Three things in a row can stand in six orders, and the permutations of the three places move them. */
export const S3: Group = symmetric(3, "S₃");
export const ORDERS = ["ABC", "BAC", "CBA", "ACB", "CAB", "BCA"];
/** What stands in place i goes to the place to which g sends i. */
export const act = (g: number, w: string) => {
  const out: string[] = [];
  [...w].forEach((x, i) => (out[S3.perms[g][i]] = x));
  return out.join("");
};
/** The one element that carries the order v to the order w. */
export const difference = (w: string, v: string) => elements(S3).find((g) => act(g, v) === w)!;
