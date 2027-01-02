export type Pair = [number, number];
/** The two steps by turns: first y becomes px − y, then x becomes qy − x. */
export const step = ([x, y]: Pair, p: number, q: number, k: number): Pair => (k % 2 ? [q * y - x, y] : [x, p * x - y]);
export function run(p: number, q: number, n: number, from: Pair = [1, 0]): Pair[] {
  const out = [from];
  for (let k = 0; k < n; k++) out.push(step(out[k], p, q, k));
  return out;
}
/** After how many steps everything returns, and stays the same from there on. */
export function returns(p: number, q: number): number {
  const a = run(p, q, 40), b = run(p, q, 40, [0, 1]);
  for (let k = 2; k <= 40; k += 2) if (a[k][0] === 1 && a[k][1] === 0 && b[k][0] === 0 && b[k][1] === 1) return k;
  return Infinity;
}
/** The two arrows of the picture, if the game is one of two mirrors. */
export function arrows(p: number, q: number): [Pair, Pair] | null {
  if (p * q >= 4 || (p === 0) !== (q === 0)) return null;
  const long = p ? Math.sqrt(q / p) : 1;
  const t = Math.acos(-Math.sqrt(p * q) / 2);
  return [[1, 0], [long * Math.cos(t), long * Math.sin(t)]];
}
