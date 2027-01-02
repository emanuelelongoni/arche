// Two dice and the symmetries that somebody trusts: the orbits on the 36 pairs, and what they say about a sum.

/** Quarter turns of a die about two of its axes, as maps of the sides 1 to 6. Opposite sides have the sum 7. Together they give all turns. */
const TURNS = [
  [1, 3, 5, 2, 4, 6],
  [3, 2, 6, 1, 5, 4],
].map((to) => (x: number) => to[x - 1]);

export type Trust = { red: boolean; green: boolean; both: boolean; swap: boolean };

/** For each of the 36 pairs (red, green), at the place 6 (red - 1) + green - 1, the number of its orbit, from 0 on. */
export function orbits(t: Trust): number[] {
  const moves: ((r: number, g: number) => [number, number])[] = [];
  for (const turn of TURNS) {
    if (t.red) moves.push((r, g) => [turn(r), g]);
    if (t.green) moves.push((r, g) => [r, turn(g)]);
    if (t.both) moves.push((r, g) => [turn(r), turn(g)]);
  }
  if (t.swap) moves.push((r, g) => [g, r]);
  const of = Array<number>(36).fill(-1);
  let k = 0;
  for (let s = 0; s < 36; s++) {
    if (of[s] >= 0) continue;
    const todo = [s];
    of[s] = k;
    while (todo.length) {
      const x = todo.pop()!;
      for (const m of moves) {
        const [r, g] = m(Math.floor(x / 6) + 1, (x % 6) + 1);
        const y = 6 * (r - 1) + g - 1;
        if (of[y] < 0) {
          of[y] = k;
          todo.push(y);
        }
      }
    }
    k++;
  }
  return of;
}

/** The sum on a clock with six hours, where 1 comes after 6. */
export const hour = (sum: number) => ((sum - 1) % 6) + 1;

/** For each orbit, how many of its pairs have the sum, and how many it has in all. With `clock` the sum is an hour from 1 to 6. */
export function shares(of: number[], sum: number, clock = false) {
  const out = Array.from({ length: Math.max(...of) + 1 }, () => ({ in: 0, all: 0 }));
  of.forEach((o, x) => {
    out[o].all++;
    const s = Math.floor(x / 6) + (x % 6) + 2;
    if ((clock ? hour(s) : s) === sum) out[o].in++;
  });
  return out;
}

/** The orbits in which the sum takes the smallest and the largest share. */
export function ends(s: { in: number; all: number }[]) {
  let [low, high] = [0, 0];
  s.forEach((o, i) => {
    if (o.in * s[low].all < s[low].in * o.all) low = i;
    if (o.in * s[high].all > s[high].in * o.all) high = i;
  });
  return { low, high };
}
