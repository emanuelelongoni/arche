// The primes of the integers and of ℤ/n as a space: equations, ideals that avoid powers, inverses, corrected idempotents, glued fractions.
import { divisors, euclid, gcd, inverse, mod, upTo } from "../ring-quotient/integers.ts";

export const primesIn = (n: number) => divisors(n).filter((d) => d > 1 && divisors(d).length === 2);

/** Integers c with c1f1 + c2f2 + c3f3 = g, the greatest common divisor, small if there are small ones. The f are positive. */
export function equation(f: number[]) {
  const g = f.reduce(gcd);
  let best: number[] | null = null;
  const size = (c: number[]) => c.reduce((s, v) => s + Math.abs(v), 0);
  for (let i = -20; i <= 20; i++)
    for (let j = -20; j <= 20; j++) {
      const k = (g - i * f[0] - j * f[1]) / f[2];
      if (Number.isInteger(k) && (!best || size([i, j, k]) < size(best))) best = [i, j, k];
    }
  if (!best) {
    const [h, u, v] = euclid(f[0], f[1]);
    const [, s, t] = euclid(h, f[2]);
    best = [s * u, s * v, t];
  }
  return { g, c: best.map((v) => v || 0) };
}
/** The sum c1·f1 + c2·f2 + … in words, without the terms that are 0. */
export const inWords = (c: number[], f: (number | string)[]) =>
  c
    .map((v, i) => [v, f[i]] as const)
    .filter(([v]) => v)
    .map(([v, x], i) => `${i ? (v < 0 ? " − " : " + ") : v < 0 ? "−" : ""}${Math.abs(v) === 1 ? "" : `${Math.abs(v)}${typeof x === "number" ? " · " : ""}`}${x}`)
    .join("");

/** For the ideals (d) of ℤ/n, d a divisor of n: the least k ≥ 0 for which a^k lies in (d), or null. */
export const caught = (n: number, a: number, d: number) => {
  let p = 1;
  for (let k = 0; k <= 12; k++, p = mod(p * a, n)) if (p % d === 0) return k;
  return null;
};
/** Those d for which (d) contains no power of a, and no larger ideal without one contains (d). */
export function largest(n: number, a: number) {
  const free = divisors(n).filter((d) => caught(n, a, d) === null);
  return free.filter((d) => !free.some((e) => e < d && d % e === 0));
}

/** The coefficients 1, −a, a², … modulo n of the inverse of 1 + aX, up to the last one before they stop or come back. */
export function series(a: number, n: number) {
  const list = [mod(1, n)];
  for (;;) {
    const next = mod(-a * list.at(-1)!, n);
    if (!next || list.includes(next)) return { list, next, stops: !next };
    list.push(next);
  }
}

/** For a in ℤ/n and b = 1 − a: the least k with (ab)^k = 0, or null, and the sum of the terms of (a + b)^(2k − 1) with at least k factors a. */
export function corrected(a: number, n: number) {
  const b = mod(1 - a, n);
  let k = 1;
  for (let p = mod(a * b, n); p; p = mod(p * a * b, n)) if (++k > 12) return { b, k: null, e: null };
  const m = 2 * k - 1;
  let e = 0;
  let binom = 1;
  for (let i = 0; i < k; i++) {
    let t = mod(binom, n);
    for (let j = 0; j < m; j++) t = mod(t * (j < m - i ? a : b), n);
    e = mod(e + t, n);
    binom = (binom * (m - i)) / (i + 1);
  }
  return { b, k, e };
}

/** The idempotent of ℤ/n that is 1 at the prime divisors in `on` and 0 at the others. */
export const step = (n: number, on: number[]) => upTo(n).find((e) => mod(e * e, n) === e && primesIn(n).every((p) => mod(e, p) === (on.includes(p) ? 1 : 0)))!;

/** The fractions a/2 and b/3 of ℤ/n, where 2 and 3 are the only primes that divide n: the hasty recipe, and the repaired one. */
export function repair(n: number, a: number, b: number) {
  let m = 0;
  while (mod(6 ** m * (3 * a - 2 * b), n)) m++;
  const [g1, g2] = [2 ** (m + 1), 3 ** (m + 1)];
  const [b1, b2] = [a * 2 ** m, b * 3 ** m];
  const [, c1, c2] = euclid(g1, g2);
  return { m, hasty: mod(b - a, n), g1, g2, b1, b2, c1, c2, s: mod(c1 * b1 + c2 * b2, n) };
}
/** Whether s equals a/f where f may be a denominator, in ℤ/n. */
export const fits = (s: number, a: number, f: number, n: number) => {
  let left = n;
  for (let g = gcd(left, f); g > 1; g = gcd(left, f)) left /= g;
  return mod(s - a * inverse(f, left)!, left) === 0;
};
