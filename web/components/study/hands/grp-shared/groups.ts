// Small finite groups with everything that a reader may want to do with them: subgroups, cosets, conjugates, orbits.
// An element is a number, the place of its permutation in a list, and 0 is the identity. A set of elements is a list of
// numbers in rising order. In a product the element on the right is applied first.

export interface Group {
  name: string;
  /** How many points its permutations move, numbered from 0. */
  points: number;
  perms: number[][];
  names: string[];
  table: number[][];
  inv: number[];
}
export type Subset = number[];

export const upTo = (n: number) => Array.from({ length: n }, (_, i) => i);
const compose = (a: number[], b: number[]) => b.map((x) => a[x]);
/** The cycles of a permutation, those of one point too. */
export function cyclesOf(p: number[]): number[][] {
  const seen = new Set<number>();
  return p.flatMap((_, i) => {
    if (seen.has(i)) return [];
    const c = [];
    for (let j = i; !seen.has(j); j = p[j]) {
      seen.add(j);
      c.push(j);
    }
    return [c];
  });
}
/** A space that does not break a line. */
export const THIN = "\u00a0";
/** (1 2)(3 4), and e for the identity. */
export const written = (p: number[]) =>
  cyclesOf(p)
    .filter((c) => c.length > 1)
    .map((c) => `(${c.map((x) => x + 1).join(THIN)})`)
    .join("") || "e";
/** A permutation of n points from its cycles, the points numbered from 1. */
export function perm(n: number, ...cycles: number[][]): number[] {
  const p = upTo(n);
  for (const c of cycles) c.forEach((x, i) => (p[x - 1] = c[(i + 1) % c.length] - 1));
  return p;
}
const rank = (p: number[]) => {
  const l = cyclesOf(p).map((c) => c.length).filter((x) => x > 1).sort((a, b) => b - a);
  return p.length - cyclesOf(p).length + l.length / 100 + (l[0] ?? 0) / 10;
};

/** The group that some permutations generate. Its elements have the names of their cycles, or those that `names` gives. */
export function generated(name: string, points: number, gens: number[][], names?: [string, number[]][]): Group {
  let perms: number[][];
  if (names) perms = names.map(([, p]) => p);
  else {
    const seen = new Map([[upTo(points).join(), upTo(points)]]);
    for (const p of seen.values())
      for (const q of gens) {
        const r = compose(q, p);
        seen.set(r.join(), r);
      }
    perms = [...seen.values()].sort((a, b) => rank(a) - rank(b) || (written(a) < written(b) ? -1 : 1));
  }
  const at = new Map(perms.map((p, i) => [p.join(), i]));
  const table = perms.map((p) => perms.map((q) => at.get(compose(p, q).join())!));
  return { name, points, perms, names: names?.map(([n]) => n) ?? perms.map(written), table, inv: table.map((row) => row.indexOf(0)) };
}

const UP = "⁰¹²³⁴⁵⁶⁷⁸⁹";
export const power = (x: string, k: number) => (k === 0 ? "e" : k === 1 ? x : x + [...String(k)].map((d) => UP[+d]).join(""));
/** The symmetries of a polygon with n corners: r is the turn that carries corner 1 to corner 2, and s leaves corner 1 where it is. */
export function dihedral(n: number, name: string): Group {
  const r = perm(n, upTo(n).map((i) => i + 1));
  const s = upTo(n).map((i) => (n - i) % n);
  const turn = (k: number) => upTo(n).map((i) => (i + k) % n);
  return generated(name, n, [r, s], [
    ...upTo(n).map((k): [string, number[]] => [power("r", k), turn(k)]),
    ...upTo(n).map((k): [string, number[]] => [(k ? power("r", k) : "") + "s", compose(turn(k), s)]),
  ]);
}
/** The turns of n things in a circle: the powers of c. */
export const cyclic = (n: number, name: string) => generated(name, n, [], upTo(n).map((k) => [power("c", k), upTo(n).map((i) => (i + k) % n)]));
/** The quaternion group, as it moves its own eight elements. */
export function quaternions(): Group {
  const names = ["1", "−1", "i", "−i", "j", "−j", "k", "−k"];
  // 1, i, j, k are 0, 1, 2, 3; the product of two units, with its sign.
  const unit = (a: number, b: number): [number, number] => (!a ? [b, 0] : !b ? [a, 0] : a === b ? [0, 1] : [6 - a - b, (b - a + 3) % 3 === 1 ? 0 : 1]);
  const times = (x: number, y: number) => {
    const [u, sign] = unit(x >> 1, y >> 1);
    return u * 2 + ((x + y + sign) % 2);
  };
  return generated("Q₈", 8, [], names.map((n, x) => [n, upTo(8).map((y) => times(x, y))]));
}
export const symmetric = (n: number, name: string) => generated(name, n, [perm(n, [1, 2]), perm(n, upTo(n).map((i) => i + 1))]);
export const alternating = (n: number, name: string) => generated(name, n, upTo(n - 2).map((i) => perm(n, [1, 2, i + 3])));

export const order = (g: Group) => g.names.length;
export const mul = (g: Group, ...xs: number[]) => xs.reduce((a, b) => g.table[a][b], 0);
/** a x a⁻¹ */
export const conj = (g: Group, a: number, x: number) => mul(g, a, x, g.inv[a]);
export const named = (g: Group, name: string) => {
  const i = g.names.indexOf(name.replaceAll(" ", THIN));
  if (i < 0) throw Error(`${g.name} has no ${name}`);
  return i;
};
export const sorted = (xs: Iterable<number>): Subset => [...new Set(xs)].sort((a, b) => a - b);
export const same = (a: Subset, b: Subset) => a.length === b.length && a.every((x, i) => x === b[i]);
export const inside = (a: Subset, b: Subset) => a.every((x) => b.includes(x));
export const meet = (a: Subset, b: Subset) => a.filter((x) => b.includes(x));

/** The smallest subgroup that contains the given elements. */
export function closure(g: Group, gens: number[]): Subset {
  const all = new Set([0]);
  for (const x of all) for (const y of gens) all.add(mul(g, x, y));
  return sorted(all);
}
export const isSubgroup = (g: Group, h: Subset) => h.includes(0) && h.every((x) => h.every((y) => h.includes(mul(g, x, y))));
/** A set cut into parts: `part` gives the whole part of an element. The parts come in the order of their first elements. */
function parts(xs: Subset, part: (x: number) => Subset): Subset[] {
  const seen = new Set<number>();
  return xs.flatMap((x) => {
    if (seen.has(x)) return [];
    const p = part(x);
    p.forEach((y) => seen.add(y));
    return [p];
  });
}
export const elements = (g: Group) => upTo(order(g));
/** The left cosets of h, itself first. */
export const leftCosets = (g: Group, h: Subset) => parts(elements(g), (x) => sorted(h.map((y) => mul(g, x, y))));
export const rightCosets = (g: Group, h: Subset) => parts(elements(g), (x) => sorted(h.map((y) => mul(g, y, x))));
export const conjugate = (g: Group, a: number, h: Subset) => sorted(h.map((x) => conj(g, a, x)));
/** The different subgroups a h a⁻¹, h first. */
export function conjugates(g: Group, h: Subset): Subset[] {
  const out: Subset[] = [];
  for (const a of elements(g)) {
    const c = conjugate(g, a, h);
    if (!out.some((d) => same(c, d))) out.push(c);
  }
  return out;
}
export const normaliser = (g: Group, h: Subset) => elements(g).filter((a) => same(conjugate(g, a, h), h));
export const isNormal = (g: Group, h: Subset) => normaliser(g, h).length === order(g);
export const core = (g: Group, h: Subset) => conjugates(g, h).reduce(meet);
export const centraliser = (g: Group, x: number, within = elements(g)) => within.filter((a) => mul(g, a, x) === mul(g, x, a));
/** The classes under conjugation by the elements of `by`. */
export const classes = (g: Group, of = elements(g), by = elements(g)) => parts(of, (x) => sorted(by.map((a) => conj(g, a, x))));
export const centre = (g: Group) => elements(g).filter((x) => centraliser(g, x).length === order(g));

/** What x does to some disjoint sets when it stands on the left: the place to which each one goes. */
export const moved = (g: Group, x: number, sets: Subset[]) => sets.map((s) => sets.findIndex((t) => t.includes(mul(g, x, s[0]))));
/** The orbits of a group of permutations, given by those that generate it. */
export function orbits(points: number, perms: number[][]): number[][] {
  return parts(upTo(points), (x) => {
    const all = new Set([x]);
    for (const y of all) for (const p of perms) all.add(p[y]);
    return sorted(all);
  });
}

/** One subgroup from each family of conjugate ones. */
export const families = (g: Group) => subgroups(g).filter((h, i, all) => !all.slice(0, i).some((k) => k.length === h.length && conjugates(g, h).some((c) => same(c, k))));

const known = new WeakMap<Group, Map<string, string>>();
/** A subgroup by few elements that generate it: ⟨(1 2), (3 4)⟩. */
export function subName(g: Group, h: Subset): string {
  if (h.length === 1) return `{${g.names[0]}}`;
  if (h.length === order(g)) return g.name;
  let mine = known.get(g);
  if (!mine) known.set(g, (mine = new Map()));
  const key = h.join();
  if (!mine.has(key)) {
    const gens = h.find((x) => closure(g, [x]).length === h.length);
    let two: number[] | undefined = gens === undefined ? undefined : [gens];
    for (const x of h) for (const y of h) if (!two && x < y && closure(g, [x, y]).length === h.length) two = [x, y];
    mine.set(key, `⟨${(two ?? h).map((x) => g.names[x]).join(", ")}⟩`);
  }
  return mine.get(key)!;
}

/** All subgroups, the small ones first. For groups of at most about sixty elements in which two elements generate each. */
export function subgroups(g: Group): Subset[] {
  const all = new Map<string, Subset>();
  for (const x of elements(g))
    for (const y of elements(g)) {
      if (y < x) continue;
      const h = closure(g, [x, y]);
      all.set(h.join(), h);
    }
  return [...all.values()].sort((a, b) => a.length - b.length || a[1] - b[1]);
}
