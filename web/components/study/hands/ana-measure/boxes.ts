// Weighing sets of four boxes. A set is a number from 1 to 15, its bits are the boxes.

export const ALL = 15;
export const boxes = (s: number) => [0, 1, 2, 3].filter((i) => (s >> i) & 1);
const vector = (s: number) => [0, 1, 2, 3].map((i) => (s >> i) & 1);
/** The other sets, the small ones first. */
export const SETS = Array.from({ length: 14 }, (_, i) => i + 1).sort((a, b) => boxes(a).length - boxes(b).length || boxes(a).join("").localeCompare(boxes(b).join("")));

/** Rows in echelon form: what the weights of these sets and of all four boxes say. */
function rows(weighed: number[]) {
  const m = [ALL, ...weighed].map(vector);
  const out: number[][] = [];
  for (let c = 0; c < 4; c++) {
    const i = m.findIndex((r) => r[c] !== 0);
    if (i < 0) continue;
    const [p] = m.splice(i, 1);
    const clear = (r: number[]) => r.map((x, k) => x * p[c] - p[k] * r[c]);
    m.forEach((r, k) => (m[k] = clear(r)));
    out.forEach((r, k) => (out[k] = clear(r)));
    out.push(p);
  }
  return out;
}
const rank = (weighed: number[]) => rows(weighed).length;
/** The weight of `s` can be calculated, whatever is in the boxes. */
export const known = (weighed: number[], s: number) => rank(weighed) === rank([...weighed, s]);
/** Two weighed sets with a common part that was not weighed, or null. */
export function unweighed(weighed: number[]): [number, number] | null {
  for (const a of weighed) for (const b of weighed) if (a < b && a & b && !weighed.includes(a & b)) return [a, b];
  return null;
}
/** A way to move sand that no scale notices, with the largest step 1, or null. */
export function unseen(weighed: number[]): number[] | null {
  const r = rows(weighed);
  const pivots = r.map((x) => x.findIndex((y) => y !== 0));
  const free = [0, 1, 2, 3].filter((c) => !pivots.includes(c)).at(-1);
  if (free === undefined) return null;
  const v = [0, 0, 0, 0];
  v[free] = 1;
  r.forEach((x, i) => (v[pivots[i]] = -x[free] / x[pivots[i]]));
  const top = Math.max(...v.map(Math.abs));
  return v.map((x) => x / top + 0);
}
