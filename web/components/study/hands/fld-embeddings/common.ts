// Polynomials with whole coefficients, over the rational numbers (p = 0) or modulo a prime p. The constant coefficient stands first.

type Poly = bigint[];
const abs = (a: bigint) => (a < BigInt(0) ? -a : a);
const gcd = (a: bigint, b: bigint): bigint => (b ? gcd(b, a % b) : abs(a));
const mod = (a: bigint, p: bigint) => ((a % p) + p) % p;

/** Without zeros at the end; over the rational numbers without a common factor, modulo p with leading coefficient 1. */
function tidy(f: Poly, p: bigint): Poly {
  const g = p ? f.map((c) => mod(c, p)) : [...f];
  while (g.length && !g.at(-1)) g.pop();
  if (!g.length) return g;
  if (!p) {
    const d = g.reduce(gcd) * (g.at(-1)! < BigInt(0) ? BigInt(-1) : BigInt(1));
    return g.map((c) => c / d);
  }
  let inv = BigInt(1);
  while (mod(inv * g.at(-1)!, p) !== BigInt(1)) inv++;
  return g.map((c) => mod(c * inv, p));
}
/** The remainder of f on division by g, up to a constant factor. */
function rest(f: Poly, g: Poly, p: bigint): Poly {
  let r = f;
  while (r.length >= g.length) {
    const [a, b, shift] = [r.at(-1)!, g.at(-1)!, r.length - g.length];
    r = tidy(r.map((c, i) => c * b - (i >= shift ? a * g[i - shift] : BigInt(0))).slice(0, -1), p);
  }
  return r;
}
export const derivative = (f: number[], p: number) => f.slice(1).map((c, i) => (p ? (((c * (i + 1)) % p) + p) % p : c * (i + 1)));
/** The common factor of highest degree of f and its derivative. */
export function shared(f: number[], p: number): number[] {
  const q = BigInt(p);
  let [a, b] = [f, derivative(f, p)].map((g) => tidy(g.map(BigInt), q));
  while (b.length) [a, b] = [b, rest(a, b, q)];
  return a.map(Number);
}
export const evaluate = (f: number[], x: number, p: number) => {
  const v = f.reduceRight((s, c) => (p ? (s * x + c) % p : s * x + c), 0);
  return p ? (v + p) % p : v;
};
/** The roots of h among the integers from −20 to 20, or modulo p, and whether they account for the whole degree. For leading coefficient 1. */
export function roots(h: number[], p: number) {
  const found: number[] = [];
  let left = h;
  for (const x of Array.from({ length: p || 41 }, (_, i) => (p ? i : i - 20)))
    while (left.length > 1 && evaluate(left, x, p) === 0) {
      if (!found.includes(x)) found.push(x);
      // Division by X − x, from the top.
      const q: number[] = [];
      left.reduceRight((c, a, i) => (i ? (q[i - 1] = p ? (((c * x + a) % p) + p) % p : c * x + a) : 0), 0);
      left = q;
    }
  return { found, all: left.length <= 1 };
}
