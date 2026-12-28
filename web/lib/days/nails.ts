// A cord round nails. A step leads the cord once over a nail: clockwise (1), from its left side to its right side, or back (-1).
// Where the cord hangs is told by its steps alone, and two neighbours that undo each other can be left out.
export type Turn = [nail: number, way: 1 | -1];
export type Cord = Turn[];
export const back = (cord: Cord): Cord => [...cord].reverse().map(([nail, way]) => [nail, -way as 1 | -1]);
/** Leaves out neighbours that undo each other, until there are none. */
export function tight(cord: Cord): Cord {
  const left: Cord = [];
  for (const turn of cord) {
    const last = left.at(-1);
    if (last && last[0] === turn[0] && last[1] === -turn[1]) left.pop();
    else left.push(turn);
  }
  return left;
}
export const without = (cord: Cord, nail: number) => cord.filter((t) => t[0] !== nail);
/** First one cord, then the other, then the first back, then the other back. */
export const both = (a: Cord, b: Cord): Cord => [...a, ...b, ...back(a), ...back(b)];
export const TRICK = both([[0, 1]], [[1, 1]]);

const r2 = (v: number) => +v.toFixed(1);
/** The line of a cord from one hook of the picture to the other, over nails at the places `xs`, all at the height `y`. */
export function line(cord: Cord, xs: number[], y: number, hooks: [number, number][], size = 1): string {
  const seen = xs.map(() => 0);
  let deep = 0;
  // Beside each nail the cord runs straight up or down, so that its bows over and under the nails join without a bend.
  const bow = (x: number, low: number, to: number) => `C${[x, low, to, low, to, y].map(r2).join(" ")}`;
  const fall = (hook: [number, number]) => y + (hook[1] - y) * 0.35;
  let d = `M${hooks[0].map(r2).join(" ")}`;
  let out = 0;
  cord.forEach(([nail, way], i) => {
    const r = (30 + 17 * seen[nail]++) * size;
    const from = xs[nail] - way * r;
    if (i) {
      const [was, before] = cord[i - 1];
      // The cord goes on in the gap between two neighbouring nails, or it passes below.
      const gap = nail - was === before && way === before;
      d += bow(out, y + (gap ? 40 + 10 * i : 96 + 24 * deep++) * size, from);
    } else {
      d += `C${[hooks[0][0] + (from - hooks[0][0]) * 0.5, y + (hooks[0][1] - y) * 0.5, from, fall(hooks[0]), from, y].map(r2).join(" ")}`;
    }
    out = xs[nail] + way * r;
    d += `A${r2(r)} ${r2(r)} 0 0 ${way === 1 ? 1 : 0} ${r2(out)} ${r2(y)}`;
  });
  return `${d}C${[out, fall(hooks[1]), hooks[1][0] + (out - hooks[1][0]) * 0.5, y + (hooks[1][1] - y) * 0.5, ...hooks[1]].map(r2).join(" ")}`;
}
