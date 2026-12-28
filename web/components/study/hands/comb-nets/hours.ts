/** Fractions modulo five. The six points are the remainders 0 to 4, and 5 stands for ∞. */

export const INF = 5;
export type Matrix = [a: number, b: number, c: number, d: number];
const mod = (x: number) => ((x % 5) + 5) % 5;
const INVERSE = [0, 1, 3, 2, 4];
/** x/y, where y = 0 gives ∞. */
const over = (x: number, y: number) => (mod(y) ? mod(x * INVERSE[mod(y)]) : INF);

/** z ↦ (az + b)/(cz + d). */
export const at = ([a, b, c, d]: Matrix, z: number) => (z === INF ? over(a, c) : over(a * z + b, c * z + d));

/** Each map once: of the four proportional matrices the one whose last number that is not 0 is 1. */
export const MAPS: Matrix[] = [];
for (let c = 0; c < 2; c++) for (let d = 0; d < 5; d++) for (let a = 0; a < 5; a++) for (let b = 0; b < 5; b++) if ((c || d === 1) && mod(a * d - b * c)) MAPS.push([a, b, c, d]);

/** The only map that sends ∞, 0 and 1 to these three different points. */
export const through = (p: number, q: number, r: number) => MAPS.find((m) => at(m, INF) === p && at(m, 0) === q && at(m, 1) === r)!;

/** The cross-ratio of four different points: where the fourth lies when the first three are at ∞, 0 and 1. */
export const cross = (p: number, q: number, r: number, s: number) => at(MAPS.find((m) => at(m, p) === INF && at(m, q) === 0 && at(m, r) === 1)!, s);

export const LONG: Matrix = [1, 1, 0, 1];
export const SHORT: Matrix = [0, 3, 1, 3];

/** A shortest list of rounds that makes a map; the rounds are done from left to right. */
export function rounds(goal: Matrix) {
  const six = [0, 1, 2, 3, 4, INF];
  const step = { long: LONG, short: SHORT, "long back": back(LONG), "short back": back(SHORT) };
  const want = six.map((z) => at(goal, z)).join();
  const found = new Map<string, string[]>([[six.join(), []]]);
  for (const [now, way] of found) {
    if (now === want) return way;
    for (const [name, m] of Object.entries(step)) {
      const next = now.split(",").map((z) => at(m, Number(z))).join();
      if (!found.has(next)) found.set(next, [...way, name]);
    }
  }
  return [];
}
const back = ([a, b, c, d]: Matrix): Matrix => [d, mod(-b), mod(-c), a];

/** The fraction in words of type: "z + 1", "3/(z + 3)". */
export function written([a, b, c, d]: Matrix) {
  const sum = (x: number, y: number) => (x ? `${x > 1 ? x : ""}z${y ? ` + ${y}` : ""}` : `${y}`);
  return c ? { over: sum(a, b), under: sum(c, d) } : { over: sum(a, b), under: "" };
}
