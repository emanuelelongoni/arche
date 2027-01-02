/** Points (a, b) in halves. To each belongs the number a + b·√2. Sums go to sums, and different points to different numbers. */
export type H = [number, number];
export const value = ([a, b]: H) => a / 2 + (b / 2) * Math.SQRT2;
export const plus = ([a, b]: H, [c, d]: H): H => [a + c, b + d];
const part = (n: number) => (n % 2 ? `${n === 1 ? "" : n}½`.replace(/^(\d+)½/, (_, k) => `${(+k - 1) / 2}½`) : String(n / 2));
/** As a sum in signs: 1½ − 2√2. */
export const sign = ([a, b]: H) => {
  const root = b ? `${Math.abs(b) === 2 ? "" : part(Math.abs(b))}√2` : "";
  if (!a) return b ? (b < 0 ? "−" : "") + root : "0";
  const first = (a < 0 ? "−" : "") + part(Math.abs(a));
  return b ? `${first} ${b < 0 ? "−" : "+"} ${root}` : first;
};
