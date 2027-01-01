export type C = [number, number];
export const plus = (a: C, b: C): C => [a[0] + b[0], a[1] + b[1]];
export const times = (a: C, b: C): C => [a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0]];
export const minus = (a: C, b: C): C => [a[0] - b[0], a[1] - b[1]];
export const over = (a: C, b: C): C => {
  const n = b[0] ** 2 + b[1] ** 2 || 1e-18;
  return [(a[0] * b[0] + a[1] * b[1]) / n, (a[1] * b[0] - a[0] * b[1]) / n];
};
export const turn = (deg: number): C => [Math.cos((deg * Math.PI) / 180), Math.sin((deg * Math.PI) / 180)];
export const mod = (a: number, n: number) => ((a % n) + n) % n;

/** Lagrange's sum of three numbers, in the given order. */
export const sum3 = (x: C[]): C => plus(x[0], plus(times(turn(120), x[1]), times(turn(240), x[2])));
export const cube = (z: C) => times(z, times(z, z));
/** For three numbers with the sum 0: the cubes of sum3 for the order given and for the order with the last two exchanged.
    Both come from one midpoint and one half difference, so they agree to the last digit if two of the numbers coincide,
    and they are conjugate if all three are real. */
export const cubes = (x: C[]): { pair: [C, C]; same: boolean } => {
  const m = times([13.5, 0], times(x[0], times(x[1], x[2])));
  const d = times([0, 1.5 * Math.sqrt(3)], times(minus(x[0], x[1]), times(minus(x[0], x[2]), minus(x[1], x[2]))));
  const same = Math.hypot(...d) < 1e-9;
  return { pair: same ? [m, m] : [plus(m, d), minus(m, d)], same };
};

/** A map k ↦ ak + b modulo a prime, from the images of 0 and 1. */
export const fromTwo = (to0: number, to1: number, p: number) => ({ a: mod(to1 - to0, p), b: to0 });
export const cyclesOf = (f: (k: number) => number, n: number) => {
  const seen = new Set<number>();
  const out: number[][] = [];
  for (let s = 0; s < n; s++) {
    const c: number[] = [];
    for (let k = s; !seen.has(k); k = f(k)) {
      seen.add(k);
      c.push(k);
    }
    if (c.length) out.push(c);
  }
  return out;
};

/** The five complex roots of x⁵ − 5x + t, the real ones first. */
export const quintic = (t: number): C[] => {
  let z = Array.from({ length: 5 }, (_, k): C => times(turn(72 * k + 20), [1.2 + Math.abs(t) ** 0.2, 0]));
  for (let i = 0; i < 400; i++)
    z = z.map((x, k) => {
      const x4 = times(times(x, x), times(x, x));
      const f = plus(times(x4, x), [t - 5 * x[0], -5 * x[1]]);
      const d = z.reduce((m, y, j) => (j === k ? m : times(m, [x[0] - y[0], x[1] - y[1]])), [1, 0] as C);
      const s = over(f, d);
      return [x[0] - s[0], x[1] - s[1]] as C;
    });
  return z.map(([a, b]): C => [a, Math.abs(b) < 1e-3 ? 0 : b]).sort((x, y) => Number(x[1] !== 0) - Number(y[1] !== 0) || x[0] - y[0] || y[1] - x[1]);
};
/** How x⁵ − 5x + t splits for the whole numbers t from −30 to 30, up to the sign of t and x. */
export const SPLITS: Record<number, string> = { 0: "x · (x⁴ − 5)", 3: "(x² + x − 1)(x³ − x² + 2x − 3)", 4: "(x − 1)²(x³ + 2x² + 3x + 4)", 22: "(x + 2)(x⁴ − 2x³ + 4x² − 8x + 11)", 28: "(x² + x + 4)(x³ − x² − 3x + 7)" };
export const MIRROR: Record<number, string> = { 0: SPLITS[0], 3: "(x² − x − 1)(x³ + x² + 2x + 3)", 4: "(x + 1)²(x³ − 2x² + 3x − 4)", 22: "(x − 2)(x⁴ + 2x³ + 4x² + 8x + 11)", 28: "(x² − x + 4)(x³ + x² − 3x − 7)" };
