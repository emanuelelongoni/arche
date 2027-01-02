/** Small groups as tables, for the tools of the readings on nilpotent groups. */

export type Table = { names: string[]; mul: number[][]; inv: number[]; e: number };

/** A group from its elements, a key for each element and the product. */
export function table<T>(all: T[], key: (x: T) => string, times: (x: T, y: T) => T, name: (x: T) => string): Table {
  const at = new Map(all.map((x, i) => [key(x), i]));
  const mul = all.map((x) => all.map((y) => at.get(key(times(x, y)))!));
  const e = mul.findIndex((row) => row.every((v, i) => v === i));
  return { names: all.map(name), mul, inv: mul.map((row) => row.indexOf(e)), e };
}

const UP = "⁰¹²³⁴⁵⁶⁷⁸⁹";
export const raised = (n: number) => String(n).replace(/\d/g, (d) => UP[+d]).replace("-", "⁻");
const power = (x: string, k: number) => (k === 0 ? "" : k === 1 ? x : x + raised(k));
const range = (n: number) => Array.from({ length: n }, (_, i) => i);
export const mod = (a: number, n: number) => ((a % n) + n) % n;

/** The symmetries of a polygon with n corners: the turns first, then the reflections. */
export const polygon = (n: number): Table =>
  table(
    [0, 1].flatMap((s) => range(n).map((r) => [r, s])),
    String,
    ([r, s], [q, t]) => [mod(r + (s ? -q : q), n), s ^ t],
    ([r, s]) => power("r", r) + (s ? "s" : "") || "e",
  );

export const cyclic = (n: number, x = "c"): Table => table(range(n), String, (a, b) => (a + b) % n, (a) => power(x, a) || "e");

/** The cycles of a permutation of 0, 1, … */
export function cycles(p: number[]): string {
  const seen = new Set<number>();
  let out = "";
  p.forEach((_, i) => {
    if (seen.has(i) || p[i] === i) return;
    const c = [];
    for (let j = i; !seen.has(j); j = p[j]) {
      seen.add(j);
      c.push(j + 1);
    }
    out += `(${c.join(" ")})`;
  });
  return out || "e";
}

/** All permutations made from the given ones. */
export function permutations(gens: number[][]): Table {
  const e = gens[0].map((_, i) => i);
  const all = [e];
  const seen = new Set([String(e)]);
  const after = (p: number[], q: number[]) => q.map((i) => p[i]);
  for (let i = 0; i < all.length; i++)
    for (const g of gens) {
      const p = after(g, all[i]);
      if (!seen.has(String(p))) {
        seen.add(String(p));
        all.push(p);
      }
    }
  return table(all, String, after, cycles);
}

export const product = (g: Table, h: Table): Table =>
  table(
    g.names.flatMap((_, i) => h.names.map((_, j) => [i, j])),
    String,
    ([a, b], [c, d]) => [g.mul[a][c], h.mul[b][d]],
    ([a, b]) => (a === g.e ? h.names[b] : b === h.e ? g.names[a] : g.names[a] + h.names[b]),
  );

/** The quaternion group with eight elements. */
export const quaternions = (): Table => {
  const L = ["1", "i", "j", "k"];
  const M = [
    [0, 1, 2, 3],
    [1, 4, 3, 6],
    [2, 7, 4, 1],
    [3, 2, 5, 4],
  ];
  return table(
    [0, 4, 1, 5, 2, 6, 3, 7],
    String,
    (a, b) => (M[a % 4][b % 4] + (a >= 4 ? 4 : 0) + (b >= 4 ? 4 : 0)) % 8,
    (a) => (a >= 4 ? "−" : "") + L[a % 4],
  );
};

/** Lists a and b of s numbers and one number c modulo p, with a·b' added in the last place. */
export function lists(s: number, p: number): Table {
  const all = range(p ** (2 * s + 1)).map((k) => range(2 * s + 1).map((i) => Math.floor(k / p ** i) % p));
  return table(all, String, (x, y) => x.map((v, i) => (v + y[i] + (i === 2 * s ? range(s).reduce((t, j) => t + x[j] * y[s + j], 0) : 0)) % p), (x) => `(${x.join("")})`);
}

export const commutator = (g: Table, a: number, b: number) => g.mul[g.mul[a][b]][g.mul[g.inv[a]][g.inv[b]]];
export const conjugate = (g: Table, a: number, x: number) => g.mul[g.mul[a][x]][g.inv[a]];

export function order(g: Table, x: number): number {
  let n = 1;
  for (let y = x; y !== g.e; y = g.mul[y][x]) n++;
  return n;
}

/** The elements that the given ones make. */
export function made(g: Table, by: number[]): Set<number> {
  const all = [g.e];
  const seen = new Set(all);
  for (let i = 0; i < all.length; i++)
    for (const x of by) {
      const y = g.mul[all[i]][x];
      if (!seen.has(y)) {
        seen.add(y);
        all.push(y);
      }
    }
  return seen;
}

/** The elements that commute with everything. */
export const centre = (g: Table) => g.names.map((_, i) => i).filter((x) => g.mul.every((_, y) => g.mul[x][y] === g.mul[y][x]));

/** The results of y → [y, x], until e appears or one of them comes back. */
export function run(g: Table, x: number, y: number): number[] {
  const out = [y];
  while (out[out.length - 1] !== g.e) {
    const z = commutator(g, out[out.length - 1], x);
    const back = out.includes(z);
    out.push(z);
    if (back) break;
  }
  return out;
}

/** The elements of g, put together if they move the normal subgroup f in the same way. */
export function motions(g: Table, f: number[]): { way: number[]; by: number[] }[] {
  const all = new Map<string, { way: number[]; by: number[] }>();
  g.names.forEach((_, a) => {
    const way = f.map((x) => f.indexOf(conjugate(g, a, x)));
    const k = String(way);
    if (!all.has(k)) all.set(k, { way, by: [] });
    all.get(k)!.by.push(a);
  });
  return [...all.values()];
}
