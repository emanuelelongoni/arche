/** Two stones and some weighings: a row says where each stone lies, 1 left, −1 right, 0 beside the balance. */
export type Plan = [number, number][];

/** Weights for the results, as whole numbers over one denominator. */
export type Weights = { num: number[]; den: number };

const dot = (a: number[], b: number[]) => a.reduce((s, x, i) => s + x * b[i], 0);
const gcd = (a: number, b: number): number => (b ? gcd(b, a % b) : Math.abs(a));
const lowest = ({ num, den }: Weights): Weights => {
  const g = num.reduce(gcd, den);
  return { num: num.map((x) => x / g), den: den / g };
};

export const column = (plan: Plan, stone: 0 | 1) => plan.map((r) => r[stone]);

/** The shortest unbiased weights for one stone, or null if no weights are unbiased. */
export function shortest(plan: Plan, stone: 0 | 1): Weights | null {
  const own = column(plan, stone);
  const other = column(plan, stone ? 0 : 1);
  const [aa, ab, bb] = [dot(own, own), dot(own, other), dot(other, other)];
  if (!aa) return null;
  if (!bb) return lowest({ num: own, den: aa });
  const den = aa * bb - ab * ab;
  return den ? lowest({ num: own.map((x, i) => bb * x - ab * other[i]), den }) : null;
}

/** If the stones can only be found together: 1 for their sum, −1 for the difference. */
export function together(plan: Plan): 1 | -1 | null {
  const [a, b] = [column(plan, 0), column(plan, 1)];
  if (!dot(a, a) || !dot(b, b)) return null;
  return a.every((x, i) => x === b[i]) ? 1 : a.every((x, i) => x === -b[i]) ? -1 : null;
}

/** The squared length of the weights, as a fraction. */
export const square = (w: Weights) => {
  const n = dot(w.num, w.num);
  const g = gcd(n, w.den * w.den);
  return { n: n / g, d: (w.den * w.den) / g };
};

/** A direction in which the weights can change and stay unbiased, in whole numbers, or null. */
export function freedom(plan: Plan): number[] | null {
  const cols = [column(plan, 0), column(plan, 1)];
  const basis: number[][] = [];
  for (const c of cols) {
    if (!dot(c, c)) continue;
    if (!basis.length) basis.push(c);
    else {
      const b = basis[0];
      const rest = c.map((x, i) => x * dot(b, b) - b[i] * dot(b, c));
      if (dot(rest, rest)) basis.push(rest);
    }
  }
  const all = basis.reduce((p, b) => p * dot(b, b), 1);
  for (let i = plan.length - 1; i >= 0; i--) {
    const v = plan.map((_, j) => (i === j ? all : 0) - basis.reduce((s, b) => s + (b[i] * b[j] * all) / dot(b, b), 0));
    if (dot(v, v)) {
      const g = v.reduce(gcd, 0);
      const sign = v.find((x) => x)! < 0 ? -1 : 1;
      return v.map((x) => (sign * x) / g || 0);
    }
  }
  return null;
}

/** The weights after some steps along a direction. */
export const walked = (w: Weights, d: number[], steps: number): Weights => lowest({ num: w.num.map((x, i) => x + steps * d[i]), den: w.den });
