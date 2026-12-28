// The plane over the field with the elements −1, 0, 1, its four lines through 0, and its matrices.
export type Matrix = [number, number, number, number];
export type Vector = [number, number];

/** A number modulo 3, as −1, 0 or 1. */
export const mod = (x: number) => ((((x + 1) % 3) + 3) % 3) - 1;
export const send = ([a, b, c, d]: Matrix, [x, y]: Vector): Vector => [mod(a * x + b * y), mod(c * x + d * y)];
export const times = (m: Matrix, n: Matrix): Matrix => {
  const [x, z] = send(m, [n[0], n[2]]);
  const [y, w] = send(m, [n[1], n[3]]);
  return [x, y, z, w];
};
export const det = ([a, b, c, d]: Matrix) => mod(a * d - b * c);
export const LINES: { name: string; along: Vector }[] = [
  { name: "the horizontal", along: [1, 0] },
  { name: "the vertical", along: [0, 1] },
  { name: "the rising", along: [1, 1] },
  { name: "the falling", along: [1, -1] },
];
const lineOf = ([x, y]: Vector) => LINES.findIndex(({ along: [a, b] }) => mod(a * y - b * x) === 0);
/** Where an invertible matrix carries each line. */
export const lines = (m: Matrix) => LINES.map((l) => lineOf(send(m, l.along)));
export const PAIRINGS = [
  [[0, 1], [2, 3]],
  [[0, 2], [1, 3]],
  [[0, 3], [1, 2]],
];
/** Which of the three ways to pair the lines a permutation of them carries to which. */
export const pairings = (p: number[]) => PAIRINGS.map(([[a, b]]) => PAIRINGS.findIndex((q) => q.some((pair) => pair.includes(p[a]) && pair.includes(p[b]))));
export function orderOf(m: Matrix) {
  let k = 1;
  for (let x = m; x.join() !== "1,0,0,1"; x = times(m, x)) k++;
  return k;
}
/** The line along which an invertible matrix slides the plane, or −1. The identity slides along each. */
export const slides = (m: Matrix) => LINES.findIndex(({ along }) => {
  const same = (v: Vector, w: Vector) => v.join() === w.join();
  return same(send(m, along), along) && ([[1, 0], [0, 1]] as Vector[]).every((w) => {
    const [x, y] = send(m, w);
    const d: Vector = [mod(x - w[0]), mod(y - w[1])];
    return !d.some(Boolean) || lineOf(d) === lineOf(along);
  });
});
export const invertible = (): Matrix[] => {
  const all = [-1, 0, 1];
  return all.flatMap((a) => all.flatMap((b) => all.flatMap((c) => all.map((d): Matrix => [a, b, c, d])))).filter((m) => det(m) !== 0);
};
