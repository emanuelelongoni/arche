/** The mathematics behind the tools of the readings on the group of an equation. */
import type { C } from "../fld-adjoin/quartic-roots.ts";

/** A polynomial in t1, t2, t3: exponents "a,b,c" with whole coefficients. */
export type Poly = Map<string, number>;
const mul = (f: Poly, g: Poly): Poly => {
  const h: Poly = new Map();
  for (const [a, u] of f)
    for (const [b, v] of g) {
      const [x, y] = [a.split(",").map(Number), b.split(",").map(Number)];
      const k = x.map((e, i) => e + y[i]).join();
      h.set(k, (h.get(k) ?? 0) + u * v);
    }
  return h;
};
const ORDERS = [[0, 1, 2], [0, 2, 1], [1, 0, 2], [1, 2, 0], [2, 0, 1], [2, 1, 0]];
/** The sum of all different monomials that arise from one by exchanging the variables. */
export const orbit = (e: number[]): Poly => new Map(ORDERS.map((o) => [o.map((i) => e[i]).join(), 1]));
export const ELEMENTARY = [orbit([1, 0, 0]), orbit([1, 1, 0]), orbit([1, 1, 1])];
export const product = (e: number[]) => e.reduce((p, n, k) => Array.from({ length: n }).reduce<Poly>((q) => mul(q, ELEMENTARY[k]), p), new Map([["0,0,0", 1]]) as Poly);
/** The terms with decreasing exponents, the leading one first. Each stands for its whole orbit. */
export const heads = (p: Poly) =>
  [...p].filter(([, c]) => c).map(([k, c]) => ({ e: k.split(",").map(Number), c })).filter(({ e }) => e[0] >= e[1] && e[1] >= e[2]).sort((x, y) => y.e[0] - x.e[0] || y.e[1] - x.e[1] || y.e[2] - x.e[2]);
/** Remove the leading term with a product of elementary symmetric polynomials, again and again. */
export function reduction(start: Poly) {
  const steps: { a: number[]; c: number; s: number[]; left: Poly }[] = [];
  let p = start;
  for (let h = heads(p)[0]; h; h = heads(p)[0]) {
    const [x, y, z] = h.e;
    const s = [x - y, y - z, z];
    const left = new Map(p);
    for (const [k, v] of product(s)) left.set(k, (left.get(k) ?? 0) - h.c * v);
    steps.push({ a: h.e, c: h.c, s, left });
    p = left;
  }
  return steps;
}

/** For x³ + px + q: the discriminant, its root if it is a square, and the coefficients of b as a polynomial in a, twice as large. */
export function others(p: number, q: number) {
  const D = -4 * p ** 3 - 27 * q ** 2;
  const d = D > 0 ? Math.round(Math.sqrt(D)) : 0;
  const square = d > 0 && d * d === D;
  // 2b = −a ± (−6p a² + 9q a − 4p²)/δ, from the leading coefficient down, as [numerator, denominator].
  const b = [1, -1].map((s) => [[-6 * p * s, 2 * d], [9 * q * s - d, 2 * d], [-4 * p * p * s, 2 * d]]);
  return { D, d, square, b };
}

export const PERMUTATIONS: number[][] = [0, 1, 2, 3].flatMap((a) => [0, 1, 2, 3].flatMap((b) => [0, 1, 2, 3].map((c) => [a, b, c, 6 - a - b - c]))).filter((s) => new Set(s).size === 4);
/** The three ways to divide 0, 1, 2, 3 into pairs: named by the partner of 0. */
export const pairing = (s: number[], k: number) => {
  const [a, b] = [s[0], s[k]];
  return a === 0 ? b : b === 0 ? a : 6 - a - b === 0 ? 0 : [1, 2, 3].find((m) => m !== a && m !== b)!;
};
/** What a permutation does to the three pairings. */
export const shadow = (s: number[]) => [1, 2, 3].map((k) => pairing(s, k));
export const even = (s: number[]) => s.every((_, i) => i < 4) && s.reduce((n, a, i) => n + s.slice(i + 1).filter((b) => b < a).length, 0) % 2 === 0;
/** Five transitive groups on four points. The corners 0, 1, 2, 3 of the square follow each other, so 0 and 2 are opposite. */
export const GROUPS: { name: string; has: (s: number[]) => boolean }[] = [
  { name: "all permutations", has: () => true },
  { name: "even ones", has: even },
  { name: "square", has: (s) => pairing(s, 2) === 2 },
  { name: "quarter turns", has: (s) => s.every((a, i) => (a - s[0] - i + 8) % 4 === 0) },
  { name: "pairs", has: (s) => shadow(s).join() === "1,2,3" },
];

/** Expressions in four roots, with the number of values under all permutations found by trying. */
export const EXPRESSIONS: { name: string; f: (x: C[]) => C; key: (s: number[]) => string }[] = (() => {
  const m = ([a, b]: C, [c, d]: C): C => [a * c - b * d, a * d + b * c];
  const p = ([a, b]: C, [c, d]: C): C => [a + c, b + d];
  const n = ([a, b]: C): C => [-a, -b];
  const two = (a: number, b: number) => [a, b].sort().join("");
  return [
    { name: "x₁x₂ + x₃x₄", f: (x) => p(m(x[0], x[1]), m(x[2], x[3])), key: (s) => [two(s[0], s[1]), two(s[2], s[3])].sort().join() },
    { name: "x₁ + x₂", f: (x) => p(x[0], x[1]), key: (s) => two(s[0], s[1]) },
    { name: "x₁x₂", f: (x) => m(x[0], x[1]), key: (s) => two(s[0], s[1]) },
    { name: "x₁ − x₂", f: (x) => p(x[0], n(x[1])), key: (s) => `${s[0]}${s[1]}` },
  ];
})();
/** The different expressions with their values at the roots, and the orbits of a group on them. */
export function ask(which: number, roots: C[], group: (s: number[]) => boolean) {
  const { f, key } = EXPRESSIONS[which];
  const all = new Map<string, { s: number[]; at: C; orbit: number }>();
  for (const s of PERMUTATIONS) if (!all.has(key(s))) all.set(key(s), { s, at: f(s.map((i) => roots[i])), orbit: -1 });
  const list = [...all.values()];
  const G = PERMUTATIONS.filter(group);
  let k = 0;
  for (const e of list) if (e.orbit < 0) {
    for (const g of G) all.get(key(e.s.map((i) => g[i])))!.orbit = k;
    k++;
  }
  const near = (a: C, b: C) => Math.hypot(a[0] - b[0], a[1] - b[1]) < 1e-6;
  const values = list.filter((e, i) => list.findIndex((d) => near(d.at, e.at)) === i).length;
  return { list, values, orbits: Array.from({ length: k }, (_, i) => list.filter((e) => e.orbit === i).length) };
}

/** Polynomials modulo p, constant term first. */
const mod = (a: number, p: number) => ((a % p) + p) % p;
const trim = (f: number[]) => { while (f.length && !f[f.length - 1]) f.pop(); return f; };
const inverse = (a: number, p: number) => { let r = 1; for (let e = p - 2, b = a; e; e >>= 1, b = (b * b) % p) if (e & 1) r = (r * b) % p; return r; };
function divide(f: number[], g: number[], p: number) {
  const r = [...f];
  const q = Array(Math.max(0, f.length - g.length + 1)).fill(0);
  const u = inverse(g[g.length - 1], p);
  for (let k = f.length - g.length; k >= 0; k--) {
    const c = (q[k] = (r[k + g.length - 1] * u) % p);
    if (c) g.forEach((a, i) => (r[k + i] = mod(r[k + i] - c * a, p)));
  }
  return [trim(q), trim(r)];
}
const gcd = (f: number[], g: number[], p: number): number[] => (g.length ? gcd(g, divide(f, g, p)[1], p) : f);
/** The degrees of the irreducible factors of f modulo p, largest first, or null if a root is repeated. */
export function pattern(f: number[], p: number): number[] | null {
  let g = trim(f.map((a) => mod(a, p)));
  if (gcd(g, trim(g.slice(1).map((a, i) => (a * (i + 1)) % p)), p).length !== 1) return null;
  const degrees: number[] = [];
  let h = [0, 1];
  for (let d = 1; g.length > 1; d++) {
    // h becomes X^(p^d) modulo g.
    let [r, b]: number[][] = [[1], divide(h, g, p)[1]];
    const times = (x: number[], y: number[]) => { const z = Array(x.length + y.length).fill(0); x.forEach((a, i) => y.forEach((c, j) => (z[i + j] = (z[i + j] + a * c) % p))); return divide(trim(z), g, p)[1]; };
    for (let e = p; e; e >>= 1, b = times(b, b)) if (e & 1) r = times(r, b);
    h = r;
    const v = [...h, ...Array(Math.max(0, 2 - h.length)).fill(0)];
    v[1] = mod(v[1] - 1, p);
    const c = gcd(g, trim(v), p);
    for (let k = 0; k < (c.length - 1) / d; k++) degrees.push(d);
    if (c.length > 1) [g, h] = [divide(g, c, p)[0], divide(h, divide(g, c, p)[0], p)[1]];
  }
  return degrees.sort((a, b) => b - a);
}
export const PRIMES = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97];
export const EQUATIONS: { name: string; f: number[]; group: string }[] = [
  { name: "x⁵ − x − 1", f: [-1, -1, 0, 0, 0, 1], group: "120" },
  { name: "x⁵ + 20x + 16", f: [16, 20, 0, 0, 0, 1], group: "60" },
  { name: "x⁴ + 1", f: [1, 0, 0, 0, 1], group: "4" },
  { name: "x⁴ + 8x + 12", f: [12, 8, 0, 0, 1], group: "12" },
];
