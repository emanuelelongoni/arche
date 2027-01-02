// Averages of roots of unity. A root is given by its number j among the n-th roots, at the angle j/n of a full turn.
const gcd = (a: number, b: number): number => (b ? gcd(b, a % b) : a);
export const mean = (n: number, js: number[], k = 1): [number, number] => {
  const s = [0, 0];
  for (const j of js) {
    const t = (2 * Math.PI * ((j * k) % n)) / n;
    s[0] += Math.cos(t) / js.length;
    s[1] += Math.sin(t) / js.length;
  }
  return [s[0], s[1]];
};
/** The lengths of the average and of its companions: every root replaced by its k-th power, for all k without a common divisor with n. */
export const lengths = (n: number, js: number[]) =>
  Array.from({ length: n }, (_, i) => i + 1)
    .filter((k) => gcd(n, k) === 1)
    .map((k) => Math.hypot(...mean(n, js, k)));
