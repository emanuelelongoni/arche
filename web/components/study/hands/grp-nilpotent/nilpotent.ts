/** The calculations behind the tools of the readings on nilpotent groups. */

/** The place of number i of n in a circle, beginning at the top and going clockwise. */
export const at = (i: number, n: number, r: number, x: number, y: number): [number, number] => {
  const w = (2 * Math.PI * i) / n - Math.PI / 2;
  return [+(x + r * Math.cos(w)).toFixed(1), +(y + r * Math.sin(w)).toFixed(1)];
};

/** One tick: a lamp is then on exactly if it differed from the next one. */
export const tick = (row: number[]) => row.map((v, i) => v ^ row[(i + 1) % row.length]);

/** A square matrix with whole numbers. */
export type Matrix = number[][];
export const times = (a: Matrix, b: Matrix): Matrix => a.map((row) => b[0].map((_, j) => row.reduce((s, v, k) => s + v * b[k][j], 0)));
/** The inverse of a matrix with ones on the diagonal and zeros below it. */
export function undo(a: Matrix): Matrix {
  const n = a.map((row, i) => row.map((v, j) => (i === j ? 0 : -v)));
  const one = a.map((row, i) => row.map((_, j) => +(i === j)));
  let sum = one;
  for (let k = 1; k < a.length; k++) sum = times(sum, n).map((row, i) => row.map((v, j) => v + one[i][j]));
  return sum;
}
export const bracket = (a: Matrix, b: Matrix): Matrix => times(times(a, b), times(undo(a), undo(b))).map((row) => row.map((v) => v + 0));

/** A walk on the grid: each step is x, X (back), y or Y (down). At a step up the corner entry changes by the horizontal coordinate a, which can be negative, and at a step down by -a. */
export type Step = "x" | "X" | "y" | "Y";
export function walk(steps: Step[]): { path: [number, number][]; c: number } {
  let [a, b, c] = [0, 0, 0];
  const path: [number, number][] = [[0, 0]];
  for (const s of steps) {
    if (s === "x") a++;
    if (s === "X") a--;
    if (s === "y") (b++, (c += a));
    if (s === "Y") (b--, (c -= a));
    path.push([a, b]);
  }
  return { path, c };
}
/** How often each unit square counts in the corner entry, by its lower left corner. */
export function squares(steps: Step[]): Map<string, number> {
  const out = new Map<string, number>();
  const { path } = walk(steps);
  steps.forEach((s, i) => {
    if (s !== "y" && s !== "Y") return;
    const [a, b] = path[i];
    const sign = (s === "y" ? 1 : -1) * Math.sign(a);
    for (let k = Math.min(a, 0); k < Math.max(a, 0); k++) {
      const key = `${k},${s === "y" ? b : b - 1}`;
      out.set(key, (out.get(key) ?? 0) + sign);
    }
  });
  for (const [k, v] of out) if (!v) out.delete(k);
  return out;
}

/** One run of a machine: each bit adds the old bits before it to which it is wired. */
export const machine = (wires: number[][], bits: number[]) => bits.map((v, i) => wires[i].reduce((s, w, j) => s ^ (w & bits[j]), v));
/** After how many runs every string is back. */
export function runs(wires: number[][]): number {
  const n = wires.length;
  const first = Array.from({ length: n }, (_, k) => Array.from({ length: n }, (_, i) => +(i === k)));
  let now = first;
  for (let k = 1; ; k++) {
    now = now.map((v) => machine(wires, v));
    if (String(now) === String(first)) return k;
  }
}
