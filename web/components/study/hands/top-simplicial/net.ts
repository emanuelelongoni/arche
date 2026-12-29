// The tyre with seven towns, unrolled. The place (a, b) is a steps to the right and b steps up to the left.
export type Place = readonly [number, number];
export const STEPS: readonly Place[] = [
  [1, 0],
  [0, 1],
  [1, 1],
  [-1, 0],
  [0, -1],
  [-1, -1],
];
/** A step as the number that it adds to the town. */
export const NAMES = ["+1", "+2", "+3", "−1", "−2", "−3"];
export const mod7 = (n: number) => ((n % 7) + 7) % 7;
export const town = (start: number, [a, b]: Place) => mod7(start + a + 2 * b);
/** Where a place stands on paper, with steps of length 1 and up as plus. */
export const paper = ([a, b]: Place): [number, number] => [a - b / 2, (b * Math.sqrt(3)) / 2];

export const places = (steps: readonly number[]) => steps.reduce<Place[]>((all, s) => [...all, [all.at(-1)![0] + STEPS[s][0], all.at(-1)![1] + STEPS[s][1]]], [[0, 0]]);

/** A field on the map: its place and its kind, 0 for {i, i+1, i+3} and 1 for {i, i+2, i+3}. Its corners go round against the clock. */
export type Field = readonly [number, number, 0 | 1];
export const corners = ([a, b, kind]: Field): Place[] => (kind ? [[a, b], [a + 1, b + 1], [a, b + 1]] : [[a, b], [a + 1, b], [a + 1, b + 1]]);
/** The same field on the tyre: its kind times 7, plus its town i. */
export const onTyre = (start: number, [a, b, kind]: Field) => kind * 7 + town(start, [a, b]);
export const fieldTowns = (f: number) => (f < 7 ? [f, mod7(f + 1), mod7(f + 3)] : [f - 7, mod7(f - 5), mod7(f - 4)]);

/** How often a closed line of points goes around a point that does not lie on it, against the clock. */
export function around(line: readonly (readonly number[])[], [x, y]: readonly number[]) {
  let turns = 0;
  line.forEach(([px, py], i) => {
    const [qx, qy] = line[(i + 1) % line.length];
    const side = (qx - px) * (y - py) - (x - px) * (qy - py);
    if (py <= y && qy > y && side > 0) turns++;
    if (py > y && qy <= y && side < 0) turns--;
  });
  return turns;
}

/** For a trip that comes back to its place on the map: each triangle inside, and how often the trip goes around it. */
export function inside(steps: readonly number[]): [Field, number][] {
  const line = places(steps);
  const [as, bs] = [line.map((p) => p[0]), line.map((p) => p[1])];
  const drawn = line.map(paper);
  const all: [Field, number][] = [];
  for (let a = Math.min(...as) - 1; a <= Math.max(...as); a++)
    for (let b = Math.min(...bs) - 1; b <= Math.max(...bs); b++)
      for (const kind of [0, 1] as const) {
        const c = corners([a, b, kind]).map(paper);
        const turns = around(drawn, [(c[0][0] + c[1][0] + c[2][0]) / 3, (c[0][1] + c[1][1] + c[2][1]) / 3]);
        if (turns) all.push([[a, b, kind], turns]);
      }
  return all;
}

/** The sum of steps (a, b) of a round trip as m (2, −1) + n (1, 3). */
export const basic = ([a, b]: Place): [number, number] => [(3 * a - b) / 7, (a + 2 * b) / 7];

/** The one tube: the fields {i, i+1, i+3} for i = 0, …, 3 and {i, i+2, i+3} for i = 0, 1, 2. The other seven are the other tube. */
export const HALF = new Set([0, 1, 2, 3, 7, 8, 9]);
/** The tubes meet in the ring 0, 1, 2 and in the ring 3, 6, 4, 5. */
export const FIRST = new Set([0, 1, 2]);
const road = (x: number, y: number) => (x < y ? `${x}${y}` : `${y}${x}`);
const roadsOf = (f: number) => {
  const [x, y, z] = fieldTowns(f);
  return [road(x, y), road(y, z), road(x, z)];
};
const IN_A = new Set([...HALF].flatMap(roadsOf));
/** For each step, whether its road lies in the first tube. The roads of the two rings lie in both, and are put there too. */
export const inA = (start: number, steps: readonly number[]) => {
  const at = places(steps).map((p) => town(start, p));
  return steps.map((_, i) => IN_A.has(road(at[i], at[i + 1])));
};
/** The border of the part in the first tube: how often each town is an end, minus how often it is a beginning. */
export function borderOfPart(start: number, steps: readonly number[]) {
  const at = places(steps).map((p) => town(start, p));
  const ends = Array<number>(7).fill(0);
  inA(start, steps).forEach((yes, i) => {
    if (!yes) return;
    ends[at[i + 1]]++;
    ends[at[i]]--;
  });
  return ends;
}
/** The sum of these numbers over the ring 3, 6, 4, 5. Over the ring 0, 1, 2 it is the negative. */
export const crossing = (ends: readonly number[]) => ends.reduce((s, n, t) => (FIRST.has(t) ? s : s + n), 0);

/** The six fields around town 0. The trip 1, 3, 2, 6, 4, 5 goes around them. */
export const HEXAGON = new Set([...Array(14).keys()].filter((f) => fieldTowns(f).includes(0)));
