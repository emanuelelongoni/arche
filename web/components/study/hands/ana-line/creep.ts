// Open intervals with whole ends, and the way from 0 to `end` that they cover.

export type Open = [number, number];
/** Creeps from 0 to the right. `used` are the intervals that carry on, and `stop` is the first point that no interval contains, or null. */
export function creep(all: Open[], end: number): { used: number[]; stop: number | null } {
  const used: number[] = [];
  let s = 0;
  for (;;) {
    let best = -1;
    all.forEach(([u, v], i) => {
      if (u < s && s < v && (best < 0 || v > all[best][1])) best = i;
    });
    if (best < 0) return { used, stop: s };
    used.push(best);
    s = all[best][1];
    if (s > end) return { used, stop: null };
  }
}
export const lengths = (all: Open[]) => all.reduce((t, [u, v]) => t + v - u, 0);
