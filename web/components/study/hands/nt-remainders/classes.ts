import { gcd } from "../numbers.ts";

export const span = (n: number, from = 0) => Array.from({ length: n }, (_, i) => i + from);
export const mod = (a: number, m: number) => ((a % m) + m) % m;
export const prime = (n: number) => n > 1 && span(n).slice(2).every((d) => n % d);

/** x to the n-th power modulo m, for m below some millions. */
export function power(x: number, n: number, m: number): number {
  let out = 1 % m;
  for (let b = mod(x, m), e = n; e; e >>= 1, b = (b * b) % m) if (e & 1) out = (out * b) % m;
  return out;
}

/** The equation y^a = x^b + c. */
export type Equation = { a: number; b: number; c: number };

/** For each class the first y with this a-th power, and the first x for which x^b + c is this class. */
export function sides({ a, b, c }: Equation, m: number): { left: Map<number, number>; right: Map<number, number> } {
  const left = new Map<number, number>();
  const right = new Map<number, number>();
  for (let x = m - 1; x >= 0; x--) {
    left.set(power(x, a, m), x);
    right.set(mod(power(x, b, m) + c, m), x);
  }
  return { left, right };
}
export const forbids = (e: Equation, m: number) => {
  const { left, right } = sides(e, m);
  return ![...left.keys()].some((k) => right.has(k));
};
/** An integer solution [x, y] with |x| ≤ 60, if there is one. */
export function whole({ a, b, c }: Equation): [number, number] | null {
  for (let i = 0; i <= 120; i++) {
    const x = i % 2 ? (i + 1) / 2 : -i / 2;
    const v = x ** b + c;
    const r = Math.round(Math.abs(v) ** (1 / a)) * (v < 0 ? -1 : 1);
    if (Math.abs(v) < 2 ** 50 && r ** a === v) return [x, r];
  }
  return null;
}

export const factors = (m: number): number[] => {
  const out: number[] = [];
  for (let p = 2, n = m; n > 1; p++) {
    let q = 1;
    while (n % p === 0) [n, q] = [n / p, q * p];
    if (q > 1) out.push(q);
  }
  return out;
};
/** The smallest x that is 1/a or 1/b modulo each prime power of m, and which of the two it is. If there is none, (ax - 1)(bx - 1) has no root modulo m. */
export function root(a: number, b: number, m: number): { x: number; parts: { q: number; r: number; den: number }[] } | null {
  const qs = factors(m);
  const den = (x: number, q: number) => [a, b].find((d) => mod(d * x - 1, q) === 0);
  const x = span(m).find((v) => qs.every((q) => den(v, q)));
  return x === undefined ? null : { x, parts: qs.map((q) => ({ q, r: x % q, den: den(x, q)! })) };
}

/** For each divisor d of n - 1 the number d + 1, and the product of those that are prime. */
export function fixed(n: number): { rows: { d: number; prime: boolean }[]; product: number } {
  const rows = span(n - 1, 1).filter((d) => (n - 1) % d === 0).map((d) => ({ d, prime: prime(d + 1) }));
  return { rows, product: rows.reduce((v, r) => (r.prime ? v * (r.d + 1) : v), 1) };
}

/** The values of a polynomial, given by its coefficients from the constant term on. */
export const values = (f: readonly number[], p: number) => span(p).map((x) => f.reduceRight((v, a) => mod(v * x + a, p), 0));
export const sumOf = (v: readonly number[], k: number, p: number) => v.reduce((s, x) => (s + power(x, k, p)) % p, 0);

/** The numerator of 1 + 1/2^k + … + 1/(p-1)^k in lowest terms, without its factors p, and how many there are. */
export function numerator(p: number, k: number): { rest: bigint; count: number; whole: bigint } {
  let [n, d] = [BigInt(0), BigInt(1)];
  for (let j = 1; j < p; j++) {
    const q = BigInt(j) ** BigInt(k);
    [n, d] = [n * q + d, d * q];
  }
  let [a, b] = [n, d];
  while (b) [a, b] = [b, a % b];
  const whole = n / a;
  const P = BigInt(p);
  let [rest, count] = [whole, 0];
  while (rest % P === BigInt(0)) [rest, count] = [rest / P, count + 1];
  return { rest, count, whole };
}

/** x² + y² + z² and the rest: coefficients of x², y², z², xy, yz, zx, x, y, z and 1. */
export const quadric = (c: readonly number[], x: number, y: number, z: number, p: number) => mod(c[0] * x * x + c[1] * y * y + c[2] * z * z + c[3] * x * y + c[4] * y * z + c[5] * z * x + c[6] * x + c[7] * y + c[8] * z + c[9], p);

/** Among 2p - 1 classes in order the positions of p with sum 0, found by sorting and exchanging. */
export function select(list: readonly number[], p: number): number[] {
  const order = span(2 * p - 1).sort((i, j) => list[i] - list[j] || i - j);
  for (let i = 0; i < p; i++) if (list[order[i]] === list[order[i + p - 1]]) return order.slice(i, i + p);
  const goal = mod(-list[order[2 * p - 2]], p);
  let ways = new Map<number, number[]>([[span(p - 1).reduce((s, i) => s + list[order[i]], 0) % p, []]]);
  for (let i = 0; i < p - 1; i++) {
    const next = new Map(ways);
    for (const [c, w] of ways) {
      const v = mod(c + list[order[i + p - 1]] - list[order[i]], p);
      if (!next.has(v)) next.set(v, [...w, i]);
    }
    ways = next;
  }
  const change = ways.get(goal)!;
  return [...span(p - 1).map((i) => order[change.includes(i) ? i + p - 1 : i]), order[2 * p - 2]];
}
export const shared = (a: number, b: number, m: number) => gcd(gcd(a, b), m);
