import { QQ, columns, q, solve, times, type Q } from "./exact.ts";

/** A polynomial by its coefficients, the constant one first. */
export type Coefficients = Q[];
/** The first relation in a list of vectors: the monic polynomial f of smallest degree with f₀·x₀ + f₁·x₁ + … = 0. */
export function relation(x: Q[][]): Coefficients {
  if (x[0].every(([n]) => !n)) return [q(1)];
  for (let k = 1; k < x.length; k++) {
    const { x: c } = solve(QQ, columns(x.slice(0, k), x[0].length), x[k]);
    if (c) return [...c.map(QQ.neg), q(1)];
  }
  throw new Error("The list has no relation.");
}
export const exact = (a: number[][]) => a.map((r) => r.map((n) => q(n)));
export const one = (n: number) => Array.from({ length: n }, (_, i) => Array.from({ length: n }, (_, j) => q(i === j ? 1 : 0)));
export const apply = (a: Q[][], v: Q[]) => times(QQ, a, v.map((x) => [x])).map((r) => r[0]);
/** v, Tv, …, up to the power that is the size. */
export const walk = (a: Q[][], v: Q[]) => a.reduce((l) => [...l, apply(a, l.at(-1)!)], [v]);
export const powers = (a: Q[][]) => a.reduce((l) => [...l, times(QQ, a, l.at(-1)!)], [one(a.length)]);
/** The smallest equation of a vector, and that of the whole operator. */
export const ofVector = (a: Q[][], v: Q[]) => relation(walk(a, v));
export const ofOperator = (a: Q[][]) => relation(powers(a).map((m) => m.flat()));
/** The remainder of p after division by the monic f. */
export function remainder(p: Q[], f: Q[]) {
  const r = [...p];
  while (r.length >= f.length) {
    const c = r.pop()!;
    f.slice(0, -1).forEach((x, i) => {
      const at = r.length - f.length + 1 + i;
      r[at] = QQ.add(r[at], QQ.neg(QQ.mul(c, x)));
    });
  }
  return r;
}
/** The real roots of t² − st + d: exact ones if there are, and in words if there are roots at all. */
export function roots(s: number, d: number): { exact?: Q[]; text?: string; near: number[] } {
  const D = s * s - 4 * d;
  const r = Math.round(Math.sqrt(Math.max(D, 0)));
  if (D < 0) return { near: [] };
  if (r * r === D) {
    const both = [q(s + r, 2), q(s - r, 2)];
    return { exact: r ? both : [both[0]], near: (r ? both : [both[0]]).map(([a, b]) => a / b) };
  }
  // √D with its square factors taken out, and halved where this is possible.
  let k = 1;
  for (let i = 2; i * i <= D; i++) while ((D / (k * k)) % (i * i) === 0) k *= i;
  const [rest, half] = [D / (k * k), s % 2 === 0 && k % 2 === 0];
  const [a, b] = half ? [s / 2, k / 2] : [s, k];
  const sum = `${a ? `${a < 0 ? "−" : ""}${Math.abs(a)} ` : ""}± ${b > 1 ? b : ""}√${rest}`;
  return { text: half ? sum : `(${sum})/2`, near: [(s + Math.sqrt(D)) / 2, (s - Math.sqrt(D)) / 2] };
}
