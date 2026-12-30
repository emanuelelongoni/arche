/** Permutations of 0, 1, 2, … as lists of images. In a product the factor on the right acts first. */
export type Perm = readonly number[];

export const one = (n: number): Perm => Array.from({ length: n }, (_, i) => i);
export const mul = (a: Perm, b: Perm): Perm => b.map((i) => a[i]);
export const inv = (a: Perm): Perm => a.reduce<number[]>((r, v, i) => ((r[v] = i), r), []);
export const com = (a: Perm, b: Perm) => mul(mul(a, b), mul(inv(a), inv(b)));
export const same = (a: Perm, b: Perm) => a.every((v, i) => v === b[i]);
const key = (a: Perm) => a.join();

/** The permutation with these cycles, written with letters from 1. */
export function cyc(n: number, ...cycles: number[][]): Perm {
  const p = [...one(n)];
  for (const c of cycles) c.forEach((v, i) => (p[v - 1] = c[(i + 1) % c.length] - 1));
  return p;
}
export function show(a: Perm) {
  const seen = new Set<number>();
  let out = "";
  a.forEach((_, i) => {
    if (seen.has(i) || a[i] === i) return;
    const c = [];
    for (let j = i; !seen.has(j); j = a[j]) {
      seen.add(j);
      c.push(j + 1);
    }
    out += `(${c.join(" ")})`;
  });
  return out || "e";
}

export type Group = { all: Perm[]; has: Set<string> };
const group = (m: Map<string, Perm>): Group => ({ all: [...m.values()], has: new Set(m.keys()) });

/** All products of the given permutations of n letters. */
export function generate(n: number, gens: readonly Perm[]): Group {
  const m = new Map<string, Perm>([[key(one(n)), one(n)]]);
  for (const x of m.values())
    for (const g of gens) {
      const y = mul(g, x);
      if (!m.has(key(y))) m.set(key(y), y);
    }
  return group(m);
}
export const contains = (g: Group, a: Perm) => g.has.has(key(a));
export const inside = (h: Group, g: Group) => h.all.every((a) => contains(g, a));
export const meet = (g: Group, h: Group): Group => group(new Map(g.all.filter((a) => contains(h, a)).map((a) => [key(a), a])));
export const stabiliser = (g: Group, x: number): Group => group(new Map(g.all.filter((a) => a[x] === x).map((a) => [key(a), a])));
const name = (g: Group) => [...g.has].sort().join(";");
const conj = (h: Group, x: Perm): Group => group(new Map(h.all.map((a) => mul(mul(x, a), inv(x))).map((a) => [key(a), a])));
export const normaliser = (g: Group, h: Group): Group => group(new Map(g.all.filter((x) => inside(conj(h, x), h)).map((a) => [key(a), a])));

/** Every subgroup: add one element at a time to those that are known. */
export function subgroups(g: Group): Group[] {
  const n = g.all[0].length;
  const start = generate(n, []);
  const found = new Map([[name(start), { h: start, gens: [] as Perm[] }]]);
  for (const { h, gens } of found.values()) {
    const tried = new Set<string>();
    for (const a of g.all) {
      if (contains(h, a) || tried.has(key(a))) continue;
      const k = generate(n, [...gens, a]);
      if (!found.has(name(k))) found.set(name(k), { h: k, gens: [...gens, a] });
      if (k.all.length === 2 * h.all.length || k.all.length === 3 * h.all.length) k.all.forEach((b) => !contains(h, b) && generate(n, [...gens, b]).all.length === k.all.length && tried.add(key(b)));
    }
  }
  return [...found.values()].map((f) => f.h).sort((a, b) => a.all.length - b.all.length);
}
/** One subgroup from each set of conjugate ones, with the number of these. */
export function upToConjugation(g: Group, list: readonly Group[]) {
  const seen = new Set<string>();
  const out: { h: Group; count: number }[] = [];
  for (const h of list) {
    if (seen.has(name(h))) continue;
    const orbit = new Set(g.all.map((x) => name(conj(h, x))));
    orbit.forEach((s) => seen.add(s));
    out.push({ h, count: orbit.size });
  }
  return out;
}
export function maximal(g: Group, list: readonly Group[]) {
  const proper = list.filter((h) => h.all.length < g.all.length);
  return proper.filter((h) => !proper.some((k) => k.all.length > h.all.length && inside(h, k)));
}
export const divisors = (n: number) => one(n).map((i) => i + 1).filter((d) => n % d === 0);
/** The divisors of the order of h for which no subgroup of h is in the list. */
export const lacking = (h: Group, list: readonly Group[]) => {
  const has = new Set(list.filter((k) => inside(k, h)).map((k) => k.all.length));
  return divisors(h.all.length).filter((d) => !has.has(d));
};

/** The maps x ↦ ax + b modulo m, for the given a. */
export const affine = (m: number, as: readonly number[]) => generate(m, [one(m).map((x) => (x + 1) % m), ...as.map((a) => one(m).map((x) => (a * x) % m))]);

/** The permutations of seven points that carry the lines {i, i + 1, i + 3} to lines. */
export function fano(): Group {
  const lines = one(7).map((i) => [i, (i + 1) % 7, (i + 3) % 7]);
  const is = new Set(lines.map((l) => [...l].sort().join()));
  const line = (x: number, y: number) => lines.find((l) => l.includes(x) && l.includes(y))!;
  const third = (x: number, y: number) => line(x, y).find((z) => z !== x && z !== y)!;
  const m = new Map<string, Perm>();
  // The images of 0, 1 and 2, which do not lie on one line, decide the rest.
  for (const a of one(7)) for (const b of one(7)) for (const c of one(7)) {
    if (a === b || a === c || b === c || third(a, b) === c) continue;
    const p: number[] = [a, b, c];
    p[third(0, 1)] = third(a, b);
    p[third(0, 2)] = third(a, c);
    p[third(1, 2)] = third(b, c);
    p[one(7).find((i) => p[i] === undefined)!] = one(7).find((i) => !p.includes(i))!;
    if (lines.every((l) => is.has(l.map((i) => p[i]).sort().join()))) m.set(key(p), p);
  }
  return group(m);
}

/** (a b c) = [(a b d), (a c e)]: every cycle of three of five letters as a commutator, so often as one wants. */
export function clever(depth: number, goal: readonly number[]): Perm[] {
  if (!depth) return [cyc(5, [...goal])];
  const [a, b, c] = goal;
  const [d, e] = [1, 2, 3, 4, 5].filter((v) => !goal.includes(v));
  return [...clever(depth - 1, [a, b, d]), ...clever(depth - 1, [a, c, e])];
}
/** The rounds of commutators, from the first choice to the last one. */
export function rounds(start: readonly Perm[]): Perm[][] {
  const out = [[...start]];
  while (out.at(-1)!.length > 1) {
    const l = out.at(-1)!;
    out.push(l.filter((_, i) => i % 2 === 0).map((a, i) => com(a, l[2 * i + 1])));
  }
  return out;
}

export type Visit = { room: number; turn: Perm };
const back = (l: Visit[]) => l.map((v) => ({ room: v.room, turn: inv(v.turn) })).reverse();
/** A list for rooms first, …, first + 2^k − 1 whose product is the cycle if all switches are on. */
export function plan(k: number, first: number, goal: readonly number[]): Visit[] {
  if (!k) return [{ room: first, turn: cyc(5, [...goal]) }];
  const [a, b, c] = goal;
  const [d, e] = [1, 2, 3, 4, 5].filter((v) => !goal.includes(v));
  const p = plan(k - 1, first, [a, b, d]);
  const q = plan(k - 1, first + 2 ** (k - 1), [a, c, e]);
  return [...p, ...q, ...back(p), ...back(q)];
}

export const SIMPLE = [60, 168, 360, 504, 660];
/** The orders of simple groups that are not commutative and divide n, for n up to 1000. */
export const inTheWay = (n: number) => SIMPLE.filter((s) => n % s === 0);

export type Square = readonly [number, number, number, number];
export const mod = (a: number, p: number) => ((a % p) + p) % p;
export const act = ([a, b, c, d]: Square, [x, y]: readonly number[], p: number) => [mod(a * x + b * y, p), mod(c * x + d * y, p)];
/** v, (α − 1)v, (α − 2)(α − 1)v, … up to the first zero, or up to α − (p − 1). */
export function hunt(m: Square, v: readonly number[], p: number) {
  const out = [v.map((x) => mod(x, p))];
  for (let c = 1; c < p && out.at(-1)!.some(Boolean); c++) {
    const w = out.at(-1)!;
    out.push(act(m, w, p).map((x, i) => mod(x - c * w[i], p)));
  }
  return out;
}
export const returns = (m: Square, p: number) => [[1, 0], [0, 1]].every((v) => one(p - 1).reduce<readonly number[]>((w) => act(m, w, p), v).every((x, i) => x === v[i]));
