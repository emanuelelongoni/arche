import { cis, mul, turns, type C } from "./leash.ts";

export const LETTERS = ["a", "b", "a⁻¹", "b⁻¹"];
export const START: C[] = [
  [0, 0],
  [Math.sqrt(3), 0],
  [-Math.sqrt(3), 0],
];
/** The place of w on one of the four loops at 0. The nails are at 2 and −2. */
export function loop(letter: number, u: number): C {
  const [c, s] = cis(letter < 2 ? u : 1 - u);
  return letter % 2 ? [-2 + 2 * c, 2 * s] : [2 - 2 * c, -2 * s];
}
/** Newton's step for z³ − 3z = w, repeated. */
function next(z: C, w: C): C {
  for (let k = 0; k < 6; k++) {
    const z2 = mul(z, z);
    const z3 = mul(z2, z);
    const f: C = [z3[0] - 3 * z[0] - w[0], z3[1] - 3 * z[1] - w[1]];
    const d: C = [3 * z2[0] - 3, 3 * z2[1]];
    const q = mul(f, [d[0], -d[1]]);
    const m = d[0] ** 2 + d[1] ** 2;
    z = [z[0] - q[0] / m, z[1] - q[1] / m];
  }
  return z;
}
export const STEPS = 240;
/** The ways of the three roots along one letter, from the places where they are. */
export function follow(letter: number, from: C[]): C[][] {
  const out = from.map((z) => [z]);
  for (let k = 1; k <= STEPS; k++) out.forEach((p) => p.push(next(p[k - 1], loop(letter, k / STEPS))));
  return out;
}
/** Which of the three starting places a root is at. */
export const which = (z: C) => START.findIndex((s) => Math.hypot(z[0] - s[0], z[1] - s[1]) < 1e-6);
/** Where the three roots end after a word, as places 0, 1, 2. */
export function ends(word: number[]): number[] {
  return word.reduce((at, l) => at.map((p) => which(follow(l, START)[p][STEPS])), [0, 1, 2]);
}
/** How often a word turns around the nail at 2 and around the one at −2. */
export function around(word: number[]): [number, number] {
  const p = word.flatMap((l) => Array.from({ length: STEPS }, (_, k) => loop(l, k / STEPS)));
  if (!p.length) return [0, 0];
  return [turns(p.map(([x, y]) => [x - 2, y])) ?? 0, turns(p.map(([x, y]) => [x + 2, y])) ?? 0];
}
