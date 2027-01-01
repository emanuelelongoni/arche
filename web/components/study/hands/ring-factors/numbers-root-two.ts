// Numbers a + b√2 with whole a and b.

export type Two = [number, number];
export const times = ([a, b]: Two, [c, d]: Two): Two => [a * c + 2 * b * d, a * d + b * c];
/** With its sign: a² − 2b². */
export const norm = ([a, b]: Two) => a * a - 2 * b * b;
/** y divided by x, if this is again such a number. */
export function quotient(y: Two, x: Two): Two | null {
  const n = norm(x);
  if (!n) return null;
  const [p, q] = times(y, [x[0], -x[1]]);
  return p % n || q % n ? null : [p / n + 0, q / n + 0];
}
export const text = ([a, b]: Two) => {
  const s = (v: number) => (v < 0 ? "−" : "") + Math.abs(v);
  if (!b) return s(a);
  const t = `${Math.abs(b) === 1 ? "" : Math.abs(b)}√2`;
  return a ? `${s(a)} ${b < 0 ? "−" : "+"} ${t}` : `${b < 0 ? "−" : ""}${t}`;
};
