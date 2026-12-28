/** A hill over the ball of radius 1: `h` holds its heights at the distances 1, 2, 4, 8, …, the first is 1 and the last 0.
 *  Between them the height is linear in the distance. */

const falls = (h: number[]) => h.slice(1).map((v, j) => h[j] - v);

/** The integral of the squared slope on the line, in the plane and in space. The ground from t to 2t is 2t, 3πt² and 28πt³/3. */
export const energy = (d: 1 | 2 | 3, h: number[]) =>
  falls(h).reduce((s, D, j) => {
    const t = 2 ** j;
    return s + (D / t) ** 2 * [2 * t, 3 * Math.PI * t * t, (28 * Math.PI * t ** 3) / 3][d - 1];
  }, 0);

/** The cheapest hill of this kind with k rings: the falls are in proportion to 2^j, equal, or in proportion to 2^(−j). */
export function cheapest(d: 1 | 2 | 3, k: number) {
  const part = Array.from({ length: k }, (_, j) => 2 ** ((2 - d) * j));
  const all = part.reduce((s, p) => s + p, 0);
  const h = [1];
  part.forEach((p, j) => h.push(j === k - 1 ? 0 : h[j] - p / all));
  return h;
}
