// Gaussian primes as stones in water, and walks on them.
import { isPrime } from "../ring-quadratic/ring.ts";

export const isStone = (x: number, y: number) => {
  const [a, b] = [Math.abs(x), Math.abs(y)];
  return a && b ? isPrime(a * a + b * b) : isPrime(a + b) && (a + b) % 4 === 3;
};
/** The steps whose length has a square of at most s2. */
export const steps = (s2: number) => {
  const r = Math.floor(Math.sqrt(s2));
  const out: [number, number][] = [];
  for (let y = -r; y <= r; y++) for (let x = -r; x <= r; x++) if ((x || y) && x * x + y * y <= s2) out.push([x, y]);
  return out;
};
/** Everything that can be reached from a stone. */
export function island(from: [number, number], s2: number) {
  const seen = new Set([from.join()]);
  const all: [number, number][] = [from];
  const by = steps(s2);
  for (const [x, y] of all)
    for (const [dx, dy] of by) {
      const z: [number, number] = [x + dx, y + dy];
      if (!seen.has(z.join()) && isStone(...z)) {
        seen.add(z.join());
        all.push(z);
      }
    }
  return all;
}
/** The stones nearest to w, and the square of their distance. */
export function shore([x, y]: [number, number]) {
  for (let r = 0; ; r += 4) {
    const near: [number, number, number][] = [];
    for (let v = -r; v <= r; v++) for (let u = -r; u <= r; u++) if (u * u + v * v <= r * r && isStone(x + u, y + v)) near.push([x + u, y + v, u * u + v * v]);
    if (!near.length) continue;
    const d2 = Math.min(...near.map((n) => n[2]));
    return { d2, at: near.filter((n) => n[2] === d2).map(([a, b]) => [a, b] as [number, number]) };
  }
}
