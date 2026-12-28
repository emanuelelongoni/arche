// A list of open sets around 0 on the line that does not shrink, and points chosen from it.
// B_n is the interval from -r to r without its ends: r is 1, 1/2, 1/4, … for n = 1, 3, 5, …, and 1 for every even n.

/** Half the length of B_n, or of V_n, the part that B_1, …, B_n have in common. */
export const radius = (n: number, common: boolean) => (n % 2 ? 2 ** -((n - 1) / 2) : common ? 2 ** -((n - 2) / 2) : 1);

/** The n-th point: the same share of the way from 0 to the end of its set in all odd places, and another share in all even ones. */
export const point = (n: number, [odd, even]: [number, number], common: boolean) => (n % 2 ? odd : even) * radius(n, common);

/** The first place from which on all points lie between -e and e, or null if there is none. */
export function settled(share: [number, number], e: number, common: boolean): number | null {
  if (!common && Math.abs(share[1]) >= e) return null;
  let n = 1;
  // From the place 60 on every set that shrinks is far smaller than each e that can be chosen.
  for (let k = 1; k < 60; k++) if (Math.abs(point(k, share, common)) >= e) n = k + 1;
  return n;
}

/** The first n for which V_n lies between -e and e as a whole. */
export function inside(e: number): number {
  let n = 1;
  while (radius(n, true) > e) n++;
  return n;
}
