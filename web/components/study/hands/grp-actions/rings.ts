// Small groups as tables, and the triples in them whose product is the identity.

export interface Group {
  name: string;
  /** The elements, the identity first. */
  names: string[];
  /** The product of the elements i and j, in this order. */
  times: (i: number, j: number) => number;
}

/** The permutations of 1, 2, 3 as the lists of their values. In a product the one on the right is applied first. */
const S3 = ["123", "231", "312", "213", "321", "132"];
const turns = (n: number, name: string): Group => ({
  name,
  names: Array.from({ length: n }, (_, i) => (i < 2 ? ["e", "r"][i] : "r" + "⁰¹²³⁴⁵"[i])),
  times: (i, j) => (i + j) % n,
});
export const GROUPS: Group[] = [
  {
    name: "the permutations of 1, 2, 3",
    names: ["e", "(1 2 3)", "(1 3 2)", "(1 2)", "(1 3)", "(2 3)"],
    times: (i, j) => S3.indexOf([...S3[j]].map((x) => S3[i][+x - 1]).join("")),
  },
  turns(6, "the turns of a hexagon"),
  turns(4, "the turns of a square"),
];

/** The one element c with abc = e. */
export const third = (g: Group, a: number, b: number) => g.names.findIndex((_, c) => g.times(g.times(a, b), c) === 0);
export type Triple = [number, number, number];
/** The triple and what one gets by turning it, each once. */
export function family(g: Group, a: number, b: number): Triple[] {
  const c = third(g, a, b);
  return a === b && b === c ? [[a, b, c]] : [[a, b, c], [b, c, a], [c, a, b]];
}
/** All families, each with a number, by the first two entries of their triples. */
export function families(g: Group): { of: Map<string, number>; three: number; one: number } {
  const of = new Map<string, number>();
  let [three, one] = [0, 0];
  g.names.forEach((_, a) =>
    g.names.forEach((_, b) => {
      if (of.has(`${a},${b}`)) return;
      const all = family(g, a, b);
      const n = all.length === 1 ? 0 : ++three;
      if (!n) one++;
      all.forEach(([x, y]) => of.set(`${x},${y}`, n));
    }),
  );
  return { of, three, one };
}
