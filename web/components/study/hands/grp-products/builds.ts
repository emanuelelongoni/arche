import { all, clock, conj, cut, generated, inverse, meet, mod, order, same, size, sorted, subgroups, upTo, type Group } from "../grp-cosets/groups.ts";

// Groups that are put together from others, and the homomorphisms between small groups.

/** All pairs (a, b), multiplied entry by entry. The pair (a, b) is the element a + |G|·b. */
export function direct(g: Group, h: Group, name = `${g.name} × ${h.name}`): Group {
  const n = size(g);
  const pairs = upTo(n * size(h)).map((x) => [x % n, Math.floor(x / n)]);
  return { name, names: pairs.map(([a, b]) => `(${g.names[a]}, ${h.names[b]})`.replaceAll(" ", "\u00a0")), t: pairs.map(([a, b]) => pairs.map(([c, d]) => g.t[a][c] + n * h.t[b][d])) };
}
export const powMod = (t: number, k: number, n: number) => upTo(k).reduce((p) => (p * t) % n, 1 % n);
/** The pairs (x, j), x modulo n and j modulo m, in which the generator of the second factor acts as multiplication by t. One needs tᵐ = 1 modulo n. */
export function twisted(n: number, m: number, t: number): Group {
  const pairs = upTo(n * m).map((i) => [i % n, Math.floor(i / n)]);
  return { name: `C${n} ⋊ C${m}`, names: pairs.map(([x, j]) => `(${x}, ${j})`.replace(" ", "\u00a0")), t: pairs.map(([x, j]) => pairs.map(([y, k]) => mod(x + powMod(t, j, n) * y, n) + n * ((j + k) % m))) };
}
/** The numbers t by which a generator of a group with m elements can act on the numbers modulo n. */
export const actions = (n: number, m: number) => upTo(n).filter((t) => t > 0 && powMod(t, m, n) === 1 % n);
/** The maps z ↦ az + b modulo 7 with a = 1, 2 or 4. The map is the element b + 7·i, where a is the i-th of them. */
export const MAPS: Group = (() => {
  const by = [1, 2, 4];
  const list = by.flatMap((a) => upTo(7).map((b) => [a, b]));
  return { name: "maps z ↦ az + b modulo 7", names: list.map(([a, b]) => `${a > 1 ? a : ""}z${b ? `+${b}` : ""}`), t: list.map(([a, b]) => list.map(([c, d]) => 7 * by.indexOf((a * c) % 7) + ((a * d + b) % 7))) };
})();
/** The triples modulo 3 with (a, b, c)(a′, b′, c′) = (a + a′, b + b′, c + c′ + ab′). */
export const TRIPLES: Group = (() => {
  const list = upTo(27).map((i) => [Math.floor(i / 9), Math.floor(i / 3) % 3, i % 3]);
  return { name: "triples modulo 3", names: list.map((l) => l.join("")), t: list.map(([a, b, c]) => list.map(([x, y, z]) => 9 * ((a + x) % 3) + 3 * ((b + y) % 3) + ((c + z + a * y) % 3))) };
})();

/** The quotient by a normal subgroup, each coset named by its first element. */
export function quotient(g: Group, n: number[], name: string, names?: (x: number) => string): Group & { of: number[] } {
  const c = cut(g, (x) => sorted(n.map((y) => g.t[x][y])));
  const of = all(g).map((x) => c.findIndex((p) => p.includes(x)));
  return { name, names: c.map((p) => (names ?? ((x) => g.names[x]))(p[0])), t: c.map((p) => c.map((q) => of[g.t[p[0]][q[0]]])), of };
}

/** A few elements that generate the group. */
export function generators(g: Group): number[] {
  const out: number[] = [];
  for (const x of all(g).sort((a, b) => order(g, b) - order(g, a))) if (!generated(g, out).includes(x)) out.push(x);
  return out;
}
/** The homomorphism from L to G with given values on generators, as the list of all its values, or null. */
export function extend(l: Group, g: Group, gens: number[], to: number[]): number[] | null {
  const f = new Map([[0, 0]]);
  for (const [x, y] of f)
    for (const [i, s] of gens.entries()) {
      const [a, b] = [l.t[x][s], g.t[y][to[i]]];
      if (!f.has(a)) f.set(a, b);
      else if (f.get(a) !== b) return null;
    }
  return all(l).map((x) => f.get(x)!);
}
export function homs(l: Group, g: Group): number[][] {
  const gens = generators(l);
  const to = gens.map((s) => all(g).filter((x) => order(l, s) % order(g, x) === 0));
  return to
    .reduce<number[][]>((lists, c) => lists.flatMap((p) => c.map((x) => [...p, x])), [[]])
    .map((p) => extend(l, g, gens, p))
    .filter((f) => f !== null);
}
export const kernel = (f: number[]) => f.flatMap((y, x) => (y ? [] : [x]));

/** The subgroups with as many elements as there are cosets of N, and those that are conjugate gathered together. */
export function candidates(g: Group, n: number[]) {
  const of = subgroups(g).filter((h) => h.length * n.length === size(g));
  const good = of.filter((h) => meet(h, n).length === 1);
  const classes: number[][][] = [];
  for (const h of good) {
    const mine = classes.find((c) => all(g).some((a) => same(sorted(h.map((x) => conj(g, a, x))), c[0])));
    if (mine) mine.push(h);
    else classes.push([h]);
  }
  return { of, good, classes };
}
/** n and h with x = nh, if H is a complement of N. */
export function split(g: Group, n: number[], h: number[], x: number): [number, number] {
  const b = h.find((y) => n.includes(g.t[x][inverse(g, y)]))!;
  return [g.t[x][inverse(g, b)], b];
}

/** Everything about a subgroup L of a product G × H, where G has n elements: the first entries A, those that stand beside e, and the same for the second entries. */
export function traces(l: number[], n: number) {
  const pairs = l.map((x) => [x % n, Math.floor(x / n)]);
  return { pairs, a: sorted(pairs.map(([x]) => x)), a0: sorted(pairs.filter(([, y]) => !y).map(([x]) => x)), b: sorted(pairs.map(([, y]) => y)), b0: sorted(pairs.filter(([x]) => !x).map(([, y]) => y)) };
}
export const C = (n: number) => clock(n, `C${"₀₁₂₃₄₅₆₇₈₉"[n]}`);
