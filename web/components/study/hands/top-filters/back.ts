// Four sequences and their cluster points.

/** All fractions between 0 and 1, by their denominators: 1/2, 1/3, 2/3, 1/4, 2/4, 3/4, … */
const fraction = (n: number) => {
  let d = 2;
  while (n > d - 1) n -= d++ - 1;
  return n / d;
};
export const TERMS = [
  { name: "−2, 3/2, −4/3, …", at: (n: number) => (n % 2 ? -1 : 1) * (1 + 1 / n), clusters: (x: number) => Math.abs(x) === 1, limit: null, which: "1 and −1 are cluster points, and no others." },
  { name: "1/2, 1/3, 2/3, 1/4, …", at: fraction, clusters: (x: number) => 0 <= x && x <= 1, limit: null, which: "Every number from 0 to 1 is a cluster point." },
  { name: "1, 1/2, 1/3, …", at: (n: number) => 1 / n, clusters: (x: number) => x === 0, limit: 0, which: "0 is the limit, and so the only cluster point." },
  { name: "1, 1/2, 3, 1/4, 5, …", at: (n: number) => (n % 2 ? n : 1 / n), clusters: (x: number) => x === 0, limit: null, which: "0 is the only cluster point, and still it is no limit." },
];
/** The first place from i on that is in the interval (or, with `inside` false, that is not), or null if there is none. A piece of 3000 places decides. */
export function next(which: number, i: number, lo: number, hi: number, inside = true): number | null {
  const { at } = TERMS[which];
  for (let j = i; j < i + 3000; j++) if ((lo < at(j) && at(j) < hi) === inside) return j;
  return null;
}
