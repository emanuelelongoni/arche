// Points of the circle in steps of 15 degrees, and the functions of cos t and sin t that belong to them.

export const PLACES = 24;
export const wrap = (k: number) => ((k % PLACES) + PLACES) % PLACES;
export const degrees = (k: number) => `${wrap(k) * 15}°`;
export const angle = (k: number) => (k * 2 * Math.PI) / PLACES;
const up = (a: number, b: number) => a - b;
export const sorted = (list: number[]) => [...list].sort(up);

/** The three ways to put four things into two pairs. */
export const WAYS = [
  [0, 1, 2, 3],
  [0, 2, 1, 3],
  [0, 3, 1, 2],
];
/** The function of degree 1 with the zeros a and b, at the angle t: cos δ − cos(t − γ). */
export const line = (a: number, b: number, t: number) => Math.cos(angle(a - b) / 2) - Math.cos(t - angle(a + b) / 2);
const pairs = (p: number[], w: number[]) => [sorted([p[w[0]], p[w[1]]]).join(), sorted([p[w[2]], p[w[3]]]).join()].sort().join("|");
/** How many of the three ways are different, if points may be at one place. */
export const factorisations = (p: number[]) => new Set(WAYS.map((w) => pairs(p, w))).size;
export const same = (a: number[], b: number[]) => sorted(a).join() === sorted(b).join();

/** The points that two lists have in common, each as often as it is in both. */
export function common(f: number[], g: number[]) {
  const rest = [...g];
  return sorted(f).filter((x) => rest.includes(x) && rest.splice(rest.indexOf(x), 1).length);
}
/** The largest lists of common divisors: parts of the common list with an even number of points that are in no other such part. */
export function largest(f: number[], g: number[]) {
  const m = common(f, g);
  return m.length % 2 ? [...new Set(m)].map((x) => m.filter((_, i) => i !== m.indexOf(x))) : [m];
}

/** Is c − z prime on the sphere, and c − y on the circle, for real and for complex coefficients? */
export const prime = (c: number, on: "sphere" | "circle", complex: boolean) => (on === "sphere" ? !complex || Math.abs(c) !== 1 : !complex && Math.abs(c) > 1);
