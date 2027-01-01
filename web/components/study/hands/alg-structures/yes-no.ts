import { gcd, lcm } from "./heaps.ts";

/** Both sides of the equation of the opening: the least common multiple of the three gcds, and the gcd of the three lcms. */
export function sides(t: number[]) {
  const pairs = [[t[0], t[1]], [t[1], t[2]], [t[2], t[0]]];
  const [low, high] = [pairs.map(([x, y]) => gcd(x, y)), pairs.map(([x, y]) => lcm(x, y))];
  return { low, high, left: low.reduce(lcm), right: high.reduce(gcd) };
}
/** The powers of primes that divide at least one of the numbers, as windows. */
export function windows(t: number[]) {
  const out: { p: number; q: number; seen: boolean[] }[] = [];
  for (let p = 2; p <= Math.max(...t); p++) {
    if ([...Array(p).keys()].slice(2).some((d) => p % d === 0)) continue;
    for (let q = p; t.some((x) => x % q === 0); q *= p) out.push({ p, q, seen: t.map((x) => x % q === 0) });
  }
  return out;
}

/** What can stand on a sheet that begins with a and b, positive numbers, if one may add: the multiples of gcd(a, b) that never occur. */
export function missing(a: number, b: number) {
  const d = gcd(a, b);
  const most = (a * b) / d;
  const can = new Set<number>();
  for (let x = 0; x <= most; x += a) for (let y = 0; x + y <= most; y += b) can.add(x + y);
  return [...Array(most / d).keys()].map((i) => (i + 1) * d).filter((x) => !can.has(x));
}
