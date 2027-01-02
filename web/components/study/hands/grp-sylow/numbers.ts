// What the number of elements allows, and calculations modulo a prime.
import { divisors, fullPower, primesOf } from "./sylow.ts";

export const upFrom1 = (n: number) => Array.from({ length: n }, (_, i) => i + 1);
export const gcd = (a: number, b: number): number => (b ? gcd(b, a % b) : a);
export const power = (c: number, k: number, q: number) => Array(k).fill(c).reduce((a, b) => (a * b) % q, 1 % q);
/** The cycles in which multiplication by c moves 1, …, q − 1. */
export function multiplied(c: number, q: number): number[][] {
  const seen = new Set<number>();
  return upFrom1(q - 1).flatMap((x) => {
    if (seen.has(x)) return [];
    const cycle = [];
    for (let y = x; !seen.has(y); y = (y * c) % q) {
      seen.add(y);
      cycle.push(y);
    }
    return [cycle];
  });
}
/** The numbers c modulo q with cᵖ = 1. */
export const roots = (p: number, q: number) => upFrom1(q - 1).filter((c) => power(c, p, q) === 1);
/** How many elements the rules a^q = e, bᵖ = e, bab⁻¹ = aˢ leave, for a prime q. */
export const left = (p: number, q: number, s: number) => (power(s, p, q) === 1 ? p * q : p);

/** What makes room for a second group with n elements: a square, or a prime that divides another one less 1. */
export function room(n: number): { square?: number; pair?: [number, number] } {
  const ps = primesOf(n);
  const square = ps.find((p) => n % (p * p) === 0);
  if (square) return { square };
  for (const p of ps) for (const q of ps) if (q % p === 1) return { pair: [p, q] };
  return {};
}
export const phi = (n: number) => upFrom1(n).filter((k) => gcd(k, n) === 1).length;

/** The numbers of Sylow p-subgroups that the theorem allows for a group with n elements. */
export const allowed = (n: number, p: number) => divisors(n / fullPower(n, p)).filter((d) => d % p === 1);
const factorial = (k: number): bigint => (k < 2 ? BigInt(1) : BigInt(k) * factorial(k - 1));
/** Whether n divides k!/2, for k > 1. */
export const fits = (n: number, k: number) => k > n || (factorial(k) / BigInt(2)) % BigInt(n) === BigInt(0);
/** The first of the four tests that excludes a simple group with n elements that is not abelian, or 0; and the prime at which it happens. */
export function test(n: number): { by: 0 | 1 | 2 | 3 | 4; p?: number } {
  const ps = primesOf(n);
  if (ps.length < 2) return { by: 1, p: ps[0] };
  if (n % 4 === 2) return { by: 2 };
  const alone = ps.findLast((p) => allowed(n, p).length === 1);
  if (alone) return { by: 3, p: alone };
  const few = ps.findLast((p) => !allowed(n, p).some((k) => k > 1 && fits(n, k)));
  return few ? { by: 4, p: few } : { by: 0 };
}
