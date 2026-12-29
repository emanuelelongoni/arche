/** Ropes between two ends: Green's function, shots from the left end, mixtures of tones, and the hanging chain. */
export const ROPES = [
  { name: "the rope in the stairwell", pull: (x: number) => 1 / 7 + x, rise: (x: number) => Math.log(1 + 7 * x) },
  { name: "an even string", pull: () => 1, rise: (x: number) => x },
];

/** How far the rope gives way at x under one push at s. */
export function gives(rope: number, x: number, s: number) {
  const r = ROPES[rope].rise;
  return (r(Math.min(x, s)) * (r(1) - r(Math.max(x, s)))) / r(1);
}

/** The shot from the left end with -(pu')' = lambda u, u = 0 and pu' = 1 there: places, heights and angles. */
export function shot(rope: number, lambda: number, n = 800) {
  const { pull } = ROPES[rope];
  const h = 1 / n;
  const turn = (x: number, t: number) => Math.cos(t) ** 2 / pull(x) + lambda * Math.sin(t) ** 2;
  const swell = (x: number, t: number) => (1 / pull(x) - lambda) * Math.sin(t) * Math.cos(t);
  let [t, l] = [0, 0];
  const out = [{ x: 0, u: 0, angle: 0 }];
  for (let i = 0; i < n; i++) {
    const x = i * h;
    const a = turn(x, t);
    const b = turn(x + h / 2, t + (h / 2) * a);
    const c = turn(x + h / 2, t + (h / 2) * b);
    const d = turn(x + h, t + h * c);
    l += (h / 6) * (swell(x, t) + 4 * swell(x + h / 2, t + (h / 2) * b) + swell(x + h, t + h * c));
    t += (h / 6) * (a + 2 * b + 2 * c + d);
    out.push({ x: x + h, u: Math.exp(l) * Math.sin(t), angle: t });
  }
  return out;
}
export const arrives = (rope: number, lambda: number) => shot(rope, lambda)[800].angle;

/** The n-th tone: the lambda for which the shot arrives after n half turns. */
export function tone(rope: number, n: number) {
  let [a, b] = [0, 12 * n * n];
  for (let i = 0; i < 40; i++) {
    const m = (a + b) / 2;
    if (arrives(rope, m) < n * Math.PI) a = m;
    else b = m;
  }
  return (a + b) / 2;
}

/** Shapes, with their shares in sin(n pi x). */
export const SHAPES = [
  { name: "a parabola", at: (x: number) => 4 * x * (1 - x), share: (n: number) => (n % 2 ? 32 / (n * Math.PI) ** 3 : 0), square: 8 / 15 },
  { name: "a plucked string", at: (x: number) => Math.min(4 * x, (4 * (1 - x)) / 3), share: (n: number) => (32 * Math.sin((n * Math.PI) / 4)) / (3 * (n * Math.PI) ** 2), square: 1 / 3 },
  { name: "the constant 1", at: () => 1, share: (n: number) => (n % 2 ? 4 / (n * Math.PI) : 0), square: 1 },
];
export const mixture = (k: number, N: number) => (x: number) => Array.from({ length: N }, (_, i) => SHAPES[k].share(i + 1) * Math.sin((i + 1) * Math.PI * x)).reduce((a, b) => a + b, 0);
/** The integral of the square of what is left over. */
export const left = (k: number, N: number) => Math.max(0, SHAPES[k].square - Array.from({ length: N }, (_, i) => SHAPES[k].share(i + 1) ** 2 / 2).reduce((a, b) => a + b, 0));

/** The function of the hanging chain, and its first zeros. */
export function chain(z: number) {
  let [sum, term] = [1, 1];
  for (let n = 1; n < 70; n++) sum += term *= -z / (n * n);
  return sum;
}
export const ZEROS = [1.4457965, 7.6178156, 18.7217517, 34.7600707];
