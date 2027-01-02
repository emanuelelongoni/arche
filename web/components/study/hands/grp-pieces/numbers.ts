/** The prime factors of n, each as often as it occurs. */
export function primes(n: number): number[] {
  const out: number[] = [];
  for (let p = 2; n > 1; p++) while (n % p === 0) out.push(p), (n /= p);
  return out;
}
const fact = (n: number): bigint => (n < 2 ? 1n : BigInt(n) * fact(n - 1));
export type Kind = "cyclic" | "polygon" | "all" | "even";
/** The number of elements, and the pieces: a prime number, or the name of a large simple group. */
export function pieces(kind: Kind, n: number): { size: bigint; list: string[] } {
  if (kind === "cyclic") return { size: BigInt(n), list: primes(n).map(String) };
  if (kind === "polygon") return { size: 2n * BigInt(n), list: ["2", ...primes(n).map(String)] };
  const small: Record<number, string[]> = { 1: [], 2: [], 3: ["3"], 4: ["3", "2", "2"] };
  const even = small[n] ?? [`A${n}`];
  if (kind === "even") return { size: n < 2 ? 1n : fact(n) / 2n, list: even };
  return { size: fact(n), list: n < 2 ? [] : ["2", ...even] };
}
/** In a list of different primes: all pairs p, q with p a divisor of q - 1. */
export const arrows = (list: number[]) => list.flatMap((p) => list.filter((q) => q !== p && (q - 1) % p === 0).map((q) => [p, q] as const));
const gcd = (a: number, b: number): number => (b ? gcd(b, a % b) : a);
/** The routes Z > aZ > 0 and Z > bZ > 0, each refined by the other. Infinity stands for a piece that looks like Z. */
export function refined(a: number, b: number) {
  const g = gcd(a, b);
  const l = (a * b) / g;
  return { g, l, table: [[g, a / g], [b / g, Infinity]], first: [1, g, a, l], second: [1, g, b, l] };
}
/** The number of complete routes through the cyclic group with n elements. */
export function ways(n: number): number {
  if (n === 1) return 1;
  return [...new Set(primes(n))].reduce((s, p) => s + ways(n / p), 0);
}
/** The lines through 0 in the plane modulo p that (x, y) -> (-y, x) keeps, each by the point (k, 1). */
export const keptLines = (p: number) => Array.from({ length: p }, (_, k) => k).filter((k) => (k * k + 1) % p === 0);
