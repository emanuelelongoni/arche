/** The motions of a regular polygon with n corners: x goes to e·x + b, modulo n. In a product the right factor acts first. */
export type Motion = [1 | -1, number];

export const mod = (x: number, n: number) => ((x % n) + n) % n;
export const after = ([e, b]: Motion, [d, c]: Motion, n: number): Motion => [(e * d) as 1 | -1, mod(e * c + b, n)];
export const back = ([e, b]: Motion, n: number): Motion => [e, mod(-e * b, n)];
export const goes = ([e, b]: Motion, x: number, n: number) => mod(e * x + b, n);
export const equal = (a: Motion, b: Motion) => a[0] === b[0] && a[1] === b[1];
export const turns = (n: number): Motion[] => Array.from({ length: n }, (_, b) => [1, b]);
export const mirrors = (n: number): Motion[] => Array.from({ length: n }, (_, b) => [-1, b]);
export const all = (n: number) => [...turns(n), ...mirrors(n)];
/** Everything that can be made of the given motions, the identity first. */
export function made(from: Motion[], n: number): Motion[] {
  const out: Motion[] = [[1, 0]];
  for (const g of out) for (const h of from) {
    const k = after(h, g, n);
    if (!out.some((x) => equal(x, k))) out.push(k);
  }
  return out;
}
/** A table of products, with the entry in row i and column j the product of element i after element j. */
export const table = (list: Motion[], n: number) => list.map((g) => list.map((h) => list.findIndex((k) => equal(k, after(g, h, n)))));
/** The four motions of a rectangle. */
export const RECTANGLE = [0, 1, 2, 3].map((i) => [0, 1, 2, 3].map((j) => i ^ j));
export const inverse = (t: number[][], i: number) => t[i].indexOf(0);
export const conjugate = (t: number[][], g: number, x: number) => t[t[g][x]][inverse(t, g)];
