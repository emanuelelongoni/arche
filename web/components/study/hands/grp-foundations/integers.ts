// Divisors, multiples and what integers can be combined to.

import { gcd, mod, upTo } from "./groups.ts";

export const lcm = (a: number, b: number) => (a && b ? Math.abs((a / gcd(a, b)) * b) : 0);
export const divisors = (n: number) => upTo(n).map((i) => i + 1).filter((d) => n % d === 0);
/** Euler's function. */
export const phi = (n: number) => upTo(n).filter((a) => gcd(a + 1, n) === 1).length;
/** The primes that divide n, each with its exponent. */
export function factored(n: number): [number, number][] {
  const out: [number, number][] = [];
  for (let p = 2; n > 1; p++) {
    let k = 0;
    while (n % p === 0) [n, k] = [n / p, k + 1];
    if (k) out.push([p, k]);
  }
  return out;
}
export const isPrime = (n: number) => factored(n).length === 1 && factored(n)[0][1] === 1;

/** How often to give each of three coins, or to get it back, so that together they make their greatest common divisor: as few coins as possible. */
export function pay(coins: [number, number, number]): [number, number, number] {
  const [a, b, c] = coins;
  const goal = coins.reduce(gcd);
  for (let s = 0; goal; s++)
    for (let x = s; x >= -s; x--)
      for (let y = s - Math.abs(x); y >= Math.abs(x) - s; y--) {
        const z = s - Math.abs(x) - Math.abs(y);
        for (const t of [z, -z]) if (x * a + y * b + t * c === goal && (a || !x) && (b || !y) && (c || !t)) return [x, y, t];
      }
  return [0, 0, 0];
}

/** For each prime the side, 0 or 1, from which its power is taken, so that the parts have no common divisor and give the least common multiple. */
export function shares(m: number, n: number) {
  const at = (k: number, p: number) => factored(k).find(([q]) => q === p)?.[1] ?? 0;
  const all = factored(lcm(m, n)).map(([p]) => ({ p, left: at(m, p), right: at(n, p), side: at(m, p) >= at(n, p) ? 0 : 1 }));
  const part = (side: number) => all.filter((x) => x.side === side).reduce((s, x) => s * x.p ** Math.max(x.left, x.right), 1);
  return { all, m: part(0), n: part(1) };
}

/** An element of order n is a product of pieces, one for each prime: the order q of the piece, and the exponent e with x = gᵉ. */
export const pieces = (n: number) =>
  factored(n).map(([p, k]) => {
    const q = p ** k;
    return { q, e: upTo(q).map((i) => (i * n) / q).find((e) => e % q === 1 % q)! };
  });

/** Which k from 0 to m·n − 1 stand in row i and column j of the table of remainders, modulo m and modulo n. */
export const cell = (m: number, n: number, i: number, j: number) => upTo(m * n).filter((k) => k % m === i && k % n === j);

/** The roots of x² + bx + c modulo n, and two of them, r and s, for which r − s and r + s + b are both different from 0 although their product is 0. */
export function roots(n: number, b: number, c: number) {
  const all = upTo(n).filter((x) => (x * x + b * x + c) % n === 0);
  const pair = all.flatMap((r) => all.map((s) => ({ r, s, u: mod(r - s, n), v: mod(r + s + b, n) }))).find((q) => q.u && q.v);
  return { all, pair };
}
