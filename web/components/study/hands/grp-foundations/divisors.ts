// The divisors of a number as a drawing: up one step is multiplying by a prime.

import { divisors, factored, isPrime } from "./integers.ts";

const WAYS: [number, number][][] = [[], [[0, 1]], [[-0.7, 0.8], [0.7, 0.8]], [[-1, 0.85], [0.35, 0.85], [1, 0.85]]];
export interface Diagram {
  all: number[];
  /** Places in a box of the width w and the height h, 1 at the bottom. */
  at: Map<number, [number, number]>;
  lines: [number, number][];
}
/** For numbers with at most three different primes. */
export function diagram(n: number, w: number, h: number): Diagram {
  const all = divisors(n);
  const primes = factored(n).map(([p]) => p);
  const way = WAYS[primes.length];
  const raw = all.map((d) => {
    const e = factored(d);
    return primes.reduce(([x, y], p, i) => ((k) => [x + k * way[i][0], y + k * way[i][1]])(e.find(([q]) => q === p)?.[1] ?? 0), [0, 0]);
  });
  const [xs, ys] = [raw.map((r) => r[0]), raw.map((r) => r[1])];
  const [l, r, top] = [Math.min(...xs), Math.max(...xs), Math.max(...ys)];
  const unit = Math.min(92, w / (r - l || 1), h / (top || 1));
  const at = new Map(all.map((d, i): [number, [number, number]] => [d, [w / 2 + (raw[i][0] - (l + r) / 2) * unit, h / 2 + (top / 2 - raw[i][1]) * unit]]));
  return { all, at, lines: all.flatMap((a) => all.filter((b) => b % a === 0 && isPrime(b / a)).map((b): [number, number] => [a, b])) };
}
