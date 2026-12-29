/** Two generators in the plane and a vector: factors that are not negative, or a wall. All numbers are whole. */
export type P = [number, number];
const det = (a: P, b: P) => a[0] * b[1] - a[1] * b[0];
const dot = (a: P, b: P) => a[0] * b[0] + a[1] * b[1];
const wall = (y: P, gens: P[], b: P) => gens.every((g) => dot(y, g) >= 0) && dot(y, b) < 0;

/** Either the factors as fractions n/d of the two generators, or a y with y·a ≥ 0 for both and y·b < 0. */
export function either(a1: P, a2: P, b: P): { f: [{ n: number; d: number }, { n: number; d: number }]; y?: undefined } | { y: P; f?: undefined } {
  const d = det(a1, a2);
  if (d !== 0) {
    const s = Math.sign(d);
    const f: [{ n: number; d: number }, { n: number; d: number }] = [{ n: s * det(b, a2), d: s * d }, { n: s * det(a1, b), d: s * d }];
    if (f[0].n >= 0 && f[1].n >= 0) return { f };
  } else {
    const [g, k] = a1[0] || a1[1] ? [a1, 0] : [a2, 1];
    const [zero, one] = [{ n: 0, d: 1 }, (h: P, l: number) => ({ n: dot(h, b), d: l })];
    if (!b[0] && !b[1]) return { f: [zero, zero] };
    for (const [h, i] of [[g, k], [a2, 1]] as [P, number][])
      if (dot(h, h) && det(h, b) === 0 && dot(h, b) > 0) return { f: i === 0 ? [one(h, dot(h, h)), zero] : [zero, one(h, dot(h, h))] };
  }
  // A wall runs along a generator, or it is perpendicular to b.
  const turn = ([x, y]: P): P => [-y, x];
  const back = ([x, y]: P): P => [y, -x];
  const minus = ([x, y]: P): P => [-x + 0, -y + 0];
  const y = [turn(a1), back(a1), turn(a2), back(a2), minus(b)].find((v) => wall(v, [a1, a2], b));
  return { y: [y![0] + 0, y![1] + 0] };
}
