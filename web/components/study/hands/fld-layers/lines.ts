/** Sums of monomials x^a y^b modulo 2, with whole exponents. Each monomial occurs once or not at all. */
export type Mono = [number, number];

export const DIRECTIONS: Mono[] = [[0, 0], [1, 0], [0, 1], [1, 1], [2, 0], [-1, 1]];

/** Add up modulo 2: what occurs twice vanishes. */
export function total(list: Mono[]) {
  const seen = new Map<string, Mono>();
  for (const m of list) seen.has(m.join()) ? seen.delete(m.join()) : seen.set(m.join(), m);
  return [...seen.values()].sort((p, q) => q[0] + q[1] - p[0] - p[1] || q[0] - p[0]);
}

/** D(c) for the derivation D = ∂x + c ∂y in characteristic 2. */
export function own(c: Mono[]) {
  const dx = c.filter(([a]) => a % 2 !== 0).map(([a, b]): Mono => [a - 1, b]);
  const dy = c.filter(([, b]) => b % 2 !== 0).map(([a, b]): Mono => [a, b - 1]);
  return total([...dx, ...c.flatMap(([a, b]) => dy.map(([u, v]): Mono => [a + u, b + v]))]);
}
