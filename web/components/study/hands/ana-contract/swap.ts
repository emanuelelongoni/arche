// The map (x, y) -> (ay, bx) of the plane.

export const step = (a: number, b: number, [x, y]: number[]): [number, number] => [a * y, b * x];
export function across(a: number, b: number, n: number): [number, number][] {
  const walk: [number, number][] = [[1, 1]];
  for (let i = 0; i < n; i++) walk.push(step(a, b, walk.at(-1)!));
  return walk;
}
/** For whole numbers a and twentieths b/20: is one step a contraction, or two, or do two leave everything alone, or turn it, or neither? */
export function verdict(a: number, twentieths: number): "one" | "two" | "all" | "turn" | "none" {
  const p = a * twentieths;
  if (a === 0 && Math.abs(twentieths) < 20) return "one";
  if (Math.abs(p) < 20) return "two";
  return p === 20 ? "all" : p === -20 ? "turn" : "none";
}
