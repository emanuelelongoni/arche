/** Two fair walkers who start together at the height h of a tooth. Followed for h² steps, or until one of them comes to the avenue, at the height 0. */

export type Run = { a: number[]; b: number[]; met: number[] };

/** Numbers between 0 and 1 that look random, always the same ones for the same seed. */
function numbers(seed: number) {
  let s = seed >>> 0;
  return () => {
    s = (s + 0x6d2b79f5) >>> 0;
    let t = Math.imul(s ^ (s >>> 15), s | 1);
    t ^= t + Math.imul(t ^ (t >>> 7), t | 61);
    return ((t ^ (t >>> 14)) >>> 0) / 2 ** 32;
  };
}

/** One run: the heights of both, and the moments at which they are together, with the start. */
export function run(h: number, seed: number): Run {
  const next = numbers(seed * 1009 + h);
  const [a, b, met] = [[h], [h], [0]];
  for (let m = 1; m <= h * h; m++) {
    a.push(a[m - 1] + (next() < 0.5 ? 1 : -1));
    b.push(b[m - 1] + (next() < 0.5 ? 1 : -1));
    if (!a[m] || !b[m]) break;
    if (a[m] === b[m]) met.push(m);
  }
  return { a, b, met };
}

/** Each meeting at the height k weighs 1/k. */
export const weight = ({ a, met }: Run) => met.reduce((s, m) => s + 1 / a[m], 0);

const known = new Map<number, { meetings: number; weight: number }>();

/** The mean number of meetings in such a run and their mean weight, calculated from the chances of all places. */
export function means(h: number) {
  const old = known.get(h);
  if (old) return old;
  let q = new Float64Array(h + h * h + 2);
  q[h] = 1;
  let [meetings, total] = [1, 1 / h];
  for (let m = 1; m <= h * h; m++) {
    const p = new Float64Array(q.length);
    for (let k = 1; k <= h + m; k++) {
      p[k] = ((k > 1 ? q[k - 1] : 0) + q[k + 1]) / 2;
      meetings += p[k] ** 2;
      total += p[k] ** 2 / k;
    }
    q = p;
  }
  const out = { meetings, weight: total };
  known.set(h, out);
  return out;
}
