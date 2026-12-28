// The smallest positive number px + ay with whole x and y.

export function combine(p: number, a: number) {
  let [r, s, x, u] = [p, a, 1, 0];
  let [y, v] = [0, 1];
  while (s) {
    const q = Math.floor(r / s);
    [r, s, x, u, y, v] = [s, r - q * s, u, x - q * u, v, y - q * v];
  }
  return { d: r, x, y };
}
