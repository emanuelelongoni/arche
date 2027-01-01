import { gcd, mod, upTo } from "../nt-division/whole.ts";
import { isPrime } from "../nt-whole/prime.ts";

export const primesOf = (n: number) => upTo(Math.abs(n) + 1).filter((p) => n && n % p === 0 && isPrime(p));
/** n without its square factors. */
export const free = (n: number) => {
  for (let k = 2; k * k <= Math.abs(n); k++) while (n % (k * k) === 0) n /= k * k;
  return n;
};
export const isSquareMod = (a: number, p: number) => {
  let [r, b, e] = [1, mod(a, p), (p - 1) / 2];
  for (; e; e = Math.floor(e / 2)) [r, b] = [e % 2 ? (r * b) % p : r, (b * b) % p];
  return r <= 1;
};
/** A place: a prime, or 0 for the real numbers. */
export type Place = number;
/** The Hilbert symbol of two integers other than 0. */
export function symbol(a: number, b: number, v: Place): 1 | -1 {
  if (!v) return a < 0 && b < 0 ? -1 : 1;
  const cut = (n: number) => {
    let e = 0;
    for (; n % v === 0; n /= v) e++;
    return [e % 2, n];
  };
  const [[i, u], [j, w]] = [cut(a), cut(b)];
  if (v === 2) {
    const half = (n: number) => (mod(n, 4) === 3 ? 1 : 0);
    const eight = (n: number) => ([3, 5].includes(mod(n, 8)) ? 1 : 0);
    return (half(u) * half(w) + i * eight(w) + j * eight(u)) % 2 ? -1 : 1;
  }
  const s = (n: number) => (isSquareMod(n, v) ? 0 : 1);
  return (i * j * s(-1) + i * s(w) + j * s(u)) % 2 ? -1 : 1;
}
/** The places where z² = ax² + by² can fail: the real numbers, 2, and the primes in a or b, without square factors. */
export const candidates = (a: number, b: number) => [...new Set([0, 2, ...primesOf(free(a)), ...primesOf(free(b))])].sort((p, q) => p - q);
export const fails = (a: number, b: number) => candidates(a, b).filter((v) => symbol(a, b, v) < 0);

/** Is n a square at the place v? */
export function squareAt(n: number, v: Place) {
  if (!v) return n > 0;
  let e = 0;
  for (; n % v === 0; n /= v) e++;
  return e % 2 === 0 && (v === 2 ? mod(n, 8) === 1 : isSquareMod(n, v));
}
/** One integer for each class modulo squares at v. */
export function classes(v: Place) {
  if (!v) return [1, -1];
  if (v === 2) return [1, 5, -1, -5, 2, 10, -2, -10];
  const e = isSquareMod(-1, v) ? upTo(v).find((x) => x > 1 && !isSquareMod(x, v))! : -1;
  return [1, e, v, e * v];
}
/** Small integers z, x with z² - ax² in the class of b at v, or null. */
export function reach(a: number, b: number, v: Place) {
  const n = v ? 3 * v + 6 : 4;
  for (let s = 0; s <= 2 * n; s++)
    for (let x = 0; x <= s; x++) {
      const m = (s - x) ** 2 - a * x * x;
      if (m && squareAt(m * b, v)) return { z: s - x, x, m };
    }
  return null;
}

/** ax² + by² = cz² + dw²: does it have a solution other than zero at v? Exactly if both halves take a common class, or one of them is 0 without its unknowns being 0. */
export function four([a, b, c, d]: number[], v: Place) {
  if (squareAt(-a * b, v) || squareAt(-c * d, v)) return true;
  return classes(v).some((t) => symbol(a * t, b * t, v) > 0 && symbol(c * t, d * t, v) > 0);
}
/** The places where one half fails to take the value t. */
export const halfFails = (a: number, b: number, t: number) => candidates(a * t, b * t).filter((v) => symbol(a * t, b * t, v) < 0);
/** Small integers with ax² + by² = ts², s > 0. */
export function represent(a: number, b: number, t: number, max = 40) {
  for (let s = 1; s <= max; s++)
    for (let x = 0; x * x * Math.abs(a) <= Math.abs(t) * s * s * (a * b > 0 ? 1 : 9); x++) {
      const y2 = (t * s * s - a * x * x) / b;
      const y = Math.round(Math.sqrt(y2));
      if (y2 >= 0 && y * y === y2) return { x, y, s };
    }
  return null;
}

export type Down = { a: number; b: number; t: number; over: number; s: number; next: number };
/** Legendre's way down for z² = ax² + by², a and b without square factors: the steps, and how it ends. */
export function descend(a0: number, b0: number) {
  let [a, b] = [free(a0), free(b0)];
  const steps: Down[] = [];
  for (;;) {
    if (a === 1 || b === 1) return { a, b, steps, end: "square" as const };
    if (Math.abs(a) > Math.abs(b)) [a, b] = [b, a];
    if (Math.abs(b) === 1) return { a, b, steps, end: "negative" as const };
    const m = Math.abs(b);
    const t = upTo(Math.floor(m / 2) + 1).find((t) => mod(t * t - a, m) === 0);
    if (t === undefined) return { a, b, steps, end: "stuck" as const, at: primesOf(b).find((p) => p > 2 && !isSquareMod(a, p))! };
    const over = (t * t - a) / b;
    const next = free(over);
    steps.push({ a, b, t, over, s: Math.round(Math.sqrt(over / next)), next });
    b = next;
  }
}
/** The way up from a square: a solution (x, y, z) of each step, the last one first. */
export function climb(steps: Down[]) {
  const out: { x: number; y: number; z: number }[] = [];
  let below: { a: number; b: number; x: number; y: number; z: number } | null = null;
  for (const st of [...steps].reverse()) {
    // a solution of Z² = aX² + next·Y², seen at once at the bottom
    let [X, Y, Z] = [0, 1, 1];
    if (below) [X, Y, Z] = below.a === st.a ? [below.x, below.y, below.z] : [below.y, below.x, below.z];
    // Y of the equation with `over` is Y / s; multiply everything by s
    [X, Z] = [X * st.s, Z * st.s];
    const v = [Z + st.t * X, st.over * Y, st.t * Z + st.a * X].map(Math.abs);
    const g = v.reduce((g, n) => gcd(g, n), 0);
    below = { a: st.a, b: st.b, x: v[0] / g, y: v[1] / g, z: v[2] / g };
    out.unshift({ x: below.x, y: below.y, z: below.z });
  }
  return out;
}

/** Which remainders y leaves in the solutions of 2y² = x⁴ - 17z⁴ at an odd prime p, one of x and z a unit. At 17 this must be x. */
export function quartic(p: number) {
  const y = new Set<number>();
  for (const [x, z] of [...upTo(p).map((x) => [x, 1]), ...upTo(p).slice(1).map((x) => [x, 0])]) {
    if (p === 17 && !x) continue;
    const r = mod(mod(x * x, p) ** 2 - 17 * z, p);
    for (const w of upTo(p)) if ((2 * w * w) % p === r) y.add(w);
  }
  return upTo(p).filter((w) => y.has(w));
}
/** One solution modulo p with at least one unknown that p does not divide, by the reason that the text gives. */
export function reason(p: number) {
  const sq = (n: number) => upTo(p).find((x) => x > 0 && mod(x * x - n, p) === 0);
  const two = sq(2);
  if (two) return { why: "two" as const, root: two };
  const minus = sq(-1);
  const u = upTo(p).find((x) => mod(mod(x * x, p) ** 2 - 17, p) === 0);
  if (!minus) return { why: "minus" as const, sol: search(p) };
  if (!sq(17)) return { why: "seventeen" as const, sol: search(p, 0) };
  return u !== undefined ? { why: "fourth" as const, x: u } : { why: "i" as const, sol: search(p), i: minus };
}
function search(p: number, x0?: number) {
  for (const x of x0 === undefined ? upTo(p) : [x0]) for (const y of upTo(p)) if (mod(2 * y * y - mod(x * x, p) ** 2 + 17, p) === 0) return { x, y };
  return null;
}
