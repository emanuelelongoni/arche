// What the tools of the readings on maps compute, on small sets and on remainders.
import { fibres, upTo } from "./maps.ts";

/** The points of the source that arrive in B. */
export const preimage = (f: number[], B: number[]) => upTo(f.length).filter((x) => B.includes(f[x]));
export const image = (f: number[], A: number[]) => [...new Set(A.map((x) => f[x]))].sort((a, b) => a - b);

/** The classes of "the same value", in the order of their values, each as the list of its elements. */
export const classes = (f: number[], m: number) => upTo(m).flatMap((y) => (fibres(f, m)[y] ? [preimage(f, [y])] : []));

/* ── A rule for remainders ───────────────────────────────────────────────────────────────── */
export type Rule = "x" | "square" | "power";
/** The remainder on division by n of x, of its square, or of 2 to the power x. */
export function value(rule: Rule, x: number, n: number): number {
  if (rule === "x") return x % n;
  if (rule === "square") return (x * x) % n;
  let v = 1 % n;
  for (let i = 0; i < x; i++) v = (2 * v) % n;
  return v;
}
/**
 * The first two whole numbers with the same remainder on division by m for which the rule gives different remainders on division by n.
 * It is enough to look at 0 and m, and at 1 and m + 1. For x: n divides m. For the square: n divides m² and m² + 2m, and so every m² + 2mx.
 * For the power: 2 to the m leaves the remainder 1, and so adding m to x never changes anything.
 */
export function clash(rule: Rule, m: number, n: number): [number, number] | null {
  for (const x of [0, 1]) if (value(rule, x, n) !== value(rule, x + m, n)) return [x, x + m];
  return null;
}

/* ── The lamp ────────────────────────────────────────────────────────────────────────────── */
export const gcd = (a: number, b: number): number => (b ? gcd(b, a % b) : a);
/** A shortest walk from day 0 to day t in steps of a and of b days, forwards or back, within the days 0 to last; null if there is none. */
export function walk(a: number, b: number, t: number, last: number): number[] | null {
  const from = new Map([[0, -1]]);
  const queue = [0];
  for (const p of queue) {
    if (p === t) {
      const way = [t];
      while (way[0]) way.unshift(from.get(way[0])!);
      return way;
    }
    for (const q of [p + a, p + b, p - a, p - b])
      if (q >= 0 && q <= last && !from.has(q)) {
        from.set(q, p);
        queue.push(q);
      }
  }
  return null;
}

/* ── The hats ────────────────────────────────────────────────────────────────────────────── */
/** What person n says, who sees the hats behind the place n of the list. All hats after the list are white (0). */
export type Plan = (ahead: number[], n: number) => number;
export const AGREED = [1, 0, 0, 1, 1, 0, 1, 0, 0, 1, 0];
export const PLANS: { name: string; says: Plan }[] = [
  { name: "say what the next one wears", says: (ahead) => ahead[0] ?? 0 },
  { name: "say black if you see an odd number of black hats", says: (ahead) => ahead.reduce((a, b) => a + b, 0) % 2 },
  { name: "say the sequence agreed upon", says: (_, n) => AGREED[n] },
];
export const said = (plan: Plan, hats: number[]) => hats.map((_, n) => plan(hats.slice(n + 1), n));
/** The person with the largest number who is right, or -1. */
export const lastRight = (plan: Plan, hats: number[]) => said(plan, hats).findLastIndex((s, n) => s === hats[n]);
