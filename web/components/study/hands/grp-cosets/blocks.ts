import { all, conj, inverse, isSubgroup, leftCosets, same, size, upTo, type Group } from "./groups.ts";

// A group cut into blocks. c[x] is the number of the block of x.

export const blockOf = (g: Group, c: number[], x: number) => all(g).filter((y) => c[y] === c[x]);
export const blocks = (g: Group, c: number[]) => [...new Set(c)].map((b) => all(g).filter((x) => c[x] === b));
export const byCosets = (g: Group, h: number[]) => {
  const p = leftCosets(g, h);
  return all(g).map((x) => p.findIndex((q) => q.includes(x)));
};
/** Two members a, a′ of one block and two members b, b′ of one block, with ab and a′b′ in different blocks. The shortest reason is found first: b = b′ or a = a′. */
export function clash(g: Group, c: number[]): [number, number, number, number] | null {
  const pairs = all(g).flatMap((x) => all(g).filter((y) => c[x] === c[y]).map((y) => [x, y]));
  pairs.sort(([a, b], [x, y]) => +(a !== b) - +(x !== y));
  for (const [b, b2] of pairs) for (const [a, a2] of pairs) if ((a === a2 || b === b2) && c[g.t[a][b]] !== c[g.t[a2][b2]]) return [a, a2, b, b2];
  return null;
}
/** How many of the squares, one for each two blocks, have more than one colour. */
export const mixed = (g: Group, c: number[]) => {
  const p = blocks(g, c);
  return p.flatMap((a) => p.map((b) => new Set(a.flatMap((x) => b.map((y) => c[g.t[x][y]]))).size)).filter((n) => n > 1).length;
};
/** Whether the blocks are the left cosets of the block of e. */
export const areCosets = (g: Group, c: number[]) => {
  const n = blockOf(g, c, 0);
  return isSubgroup(g, n) && leftCosets(g, n).every((p) => same(p, blockOf(g, c, p[0])));
};
/** An h in H and a b with b⁻¹hb outside of H. */
export function thrown(g: Group, h: number[]): [number, number] | null {
  for (const b of all(g)) for (const x of h) if (!h.includes(conj(g, inverse(g, b), x))) return [x, b];
  return null;
}
/** The next block for x: one of the others that are there or, if x is not alone, a new one. After the last comes the first again. */
export function recolour(g: Group, c: number[], x: number, most: number): number[] {
  const others = [...new Set(c.filter((_, y) => y !== x))].sort((a, b) => a - b);
  const fresh = upTo(size(g) + 1).find((b) => !others.includes(b))!;
  const open = (others.includes(c[x]) && fresh < most ? [...others, fresh] : others).sort((a, b) => a - b);
  const next = open.find((b) => b > c[x]) ?? open[0] ?? c[x];
  return c.map((v, y) => (y === x ? next : v));
}
