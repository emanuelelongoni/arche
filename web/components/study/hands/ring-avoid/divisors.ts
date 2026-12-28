// Ideals of the integers that contain m: one for each divisor of m. Which of them contain no element of S?

export const divisorsOf = (m: number) => Array.from({ length: m }, (_, i) => i + 1).filter((d) => m % d === 0);
export type Kind = "powers" | "two";
/** An element of S that d divides: of all powers of s, or of 1 and s only. */
export function hit(d: number, s: number, kind: Kind) {
  let x = 1;
  for (let k = 0; k <= (kind === "powers" ? 7 : 1); k++, x *= s) if (x % d === 0) return x;
  return null;
}
/** The divisors whose ideal avoids S, and those among them that cannot be enlarged. */
export function avoiding(m: number, s: number, kind: Kind) {
  const free = divisorsOf(m).filter((d) => hit(d, s, kind) === null);
  return { free, largest: free.filter((d) => !free.some((e) => e < d && d % e === 0)) };
}
