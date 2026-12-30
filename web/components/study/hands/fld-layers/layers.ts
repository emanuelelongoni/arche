/** The mathematics behind the tools of the readings on separable extensions. */

/** A term: its exponent in X, and its coefficient as a product of powers of s and t (none of them for 1). */
export type Term = { x: number; s?: number; t?: number };

/** All of these are linear in t, and no common factor remains. So they are irreducible in every characteristic. */
export const POLYNOMIALS: Term[][] = [
  [{ x: 6 }, { x: 0, t: 1 }],
  [{ x: 9 }, { x: 0, t: 1 }],
  [{ x: 9 }, { x: 3, t: 1 }, { x: 0, t: 1 }],
  [{ x: 10 }, { x: 0, t: 1 }],
  [{ x: 12 }, { x: 2, t: 1 }, { x: 0, t: 1 }],
  [{ x: 12 }, { x: 4, t: 1 }, { x: 0, t: 1 }],
];

/** The largest power of the characteristic p that divides all exponents: how often each root is repeated. */
export function repeated(f: Term[], p: number) {
  let q = 1;
  if (p) while (f.every((c) => c.x % (q * p) === 0)) q *= p;
  return q;
}

/** The minimal polynomial of a to the power p^k, if f is that of a. */
export function afterPowers(f: Term[], p: number, k: number): Term[] {
  let g = f;
  for (let i = 0; i < k; i++)
    g = repeated(g, p) > 1 ? g.map((c) => ({ ...c, x: c.x / p })) : g.map((c) => ({ ...c, s: (c.s ?? 0) * p, t: (c.t ?? 0) * p }));
  return g;
}

/** The images of b√2 + c√3 + d√6 under the four choices of signs, in this order: ++, −+, +−, −−. */
export const images = (b: number, c: number, d: number) =>
  [[1, 1], [-1, 1], [1, -1], [-1, -1]].map(([u, v]) => ({ u, v, at: u * b * Math.SQRT2 + v * c * Math.sqrt(3) + u * v * d * Math.sqrt(6) }));

/** How many of the images are different. The three roots are independent, so only the digits decide. */
export const different = (b: number, c: number, d: number) => [1, 2, 4, 4][[b, c, d].filter(Boolean).length];

/** Modulo 3, coefficients from the constant term upwards. */
export const derivative = (f: number[]) => f.slice(1).map((c, i) => (c * (i + 1)) % 3);
export const parts = (f: number[]) => [0, 1, 2].map((r) => f.map((c, i) => (i % 3 === r ? c : 0)));

/** b³ = s, c³ = t and i² = −1 modulo 3. The line is the field of degree 3 that belongs to the element. */
export const ELEMENTS = [
  { name: "b", line: "b", i: false },
  { name: "c", line: "c", i: false },
  { name: "b + c", line: "b + c", i: false },
  { name: "bc", line: "bc", i: false },
  { name: "i", line: "", i: true },
  { name: "b + i", line: "b", i: true },
  { name: "c + i", line: "c", i: true },
];

/** The field that the chosen elements generate: hidden directions, visible places, and as few generators as possible. */
export function packed(chosen: number[]) {
  const all = chosen.map((k) => ELEMENTS[k]);
  const lines = [...new Set(all.map((e) => e.line).filter(Boolean))];
  const i = all.some((e) => e.i);
  const n = Math.min(2, lines.length);
  const few = lines.slice(0, n);
  if (i) few[0] = few.length ? `${few[0]} + i` : "i";
  return { n, i, degree: 3 ** n * (i ? 2 : 1), few };
}
