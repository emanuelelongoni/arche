// The mathematics behind the pieces, without a page, so that check.mjs can test it.

export const steps = {
  half: { name: "$\\frac12x+1$", f: (x) => x / 2 + 1, from: 0, box: [-1, 5] },
  double: { name: "$2x-2$", f: (x) => 2 * x - 2, from: 2.05, box: [-4, 8] },
  cos: { name: "$\\cos x$", f: Math.cos, from: 0, box: [-0.5, 1.5] },
  cubic: { name: "$1-x^3$", f: (x) => 1 - x ** 3, from: 0.7, box: [-0.2, 1.2] },
  frac: { name: "$\\dfrac1{1+x^2}$", f: (x) => 1 / (1 + x * x), from: 0, box: [-0.2, 1.2] },
  mean: { name: "$\\frac12\\left(x+\\frac2x\\right)$", f: (x) => (x + 2 / x) / 2, from: 0.4, box: [0, 3.2] },
  away: { name: "$x+\\dfrac1x$", f: (x) => x + 1 / x, from: 1, box: [0, 10] },
  sin: { name: "$\\sin x$", f: Math.sin, from: 1, box: [-0.2, 1.2] },
};

export const orbits = { Mars: 0.0934, Halley: 0.967 };
export function kepler(M, e) {
  let a = M - e;
  let b = M + e;
  for (let i = 0; i < 80; i++) {
    const c = (a + b) / 2;
    if (c - e * Math.sin(c) < M) a = c;
    else b = c;
  }
  return (a + b) / 2;
}

/** Presses until x³ + x = 1 is solved to ten digits by x - f(x)/m, or null. */
export function presses(m, most = 400) {
  const p = 0.6823278038280193;
  let x = 1;
  for (let n = 0; n <= most; n++) {
    if (Math.abs(x - p) < 1e-10) return n;
    x -= (x ** 3 + x - 1) / m;
    if (!(Math.abs(x) < 1e6)) return null;
  }
  return null;
}

/** One step for y' = F(t, y): y becomes a + ∫F(s, y(s))ds, by trapezoids on equal parts of length h. */
export function integrate(F, a, y, h) {
  const out = [a];
  for (let i = 1; i < y.length; i++) out.push(out[i - 1] + (h / 2) * (F((i - 1) * h, y[i - 1]) + F(i * h, y[i])));
  return out;
}

/** Moves some maps [a, b, c, d, e, f] from their usual window into the unit square: (x, y) goes to (sx + u, sy + v). */
const into = (maps, s, u, v) => maps.map(([a, b, c, d, e, f]) => [a, b, c, d, s * e + u - a * u - b * v, s * f + v - c * u - d * v]);
/** Maps of the plane; the sheet shows the unit square, y upwards, and some of them send a part of it outside: x' = ax + by + e, y' = cx + dy + f. */
export const machines = {
  "Three halves": [[0.5, 0, 0, 0.5, 0, 0], [0.5, 0, 0, 0.5, 0.5, 0], [0.5, 0, 0, 0.5, 0.25, 0.5]],
  "Eight thirds": [0, 1, 2].flatMap((i) => [0, 1, 2].filter((j) => i !== 1 || j !== 1).map((j) => [1 / 3, 0, 0, 1 / 3, i / 3, j / 3])),
  "Two turned": into([[0.5, -0.5, 0.5, 0.5, 0, 0], [-0.5, -0.5, 0.5, -0.5, 1, 0]], 0.62, 0.24, 0.3),
  Fern: into([[0, 0, 0, 0.16, 0, 0], [0.85, 0.04, -0.04, 0.85, 0, 1.6], [0.2, -0.26, 0.23, 0.22, 0, 1.6], [-0.15, 0.28, 0.26, 0.24, 0, 0.44]], 0.098, 0.47, 0.01),
};
export const apply = ([a, b, c, d, e, f], [x, y]) => [a * x + b * y + e, c * x + d * y + f];
/** The factor by which a map shrinks at least: its larger singular value. */
export function factor([a, b, c, d]) {
  const s = a * a + b * b + c * c + d * d;
  return Math.sqrt((s + Math.sqrt(Math.max(0, s * s - 4 * (a * d - b * c) ** 2))) / 2);
}

/** Newton's method for z³ = 1: which root, and after how many steps the place is less than 0.001 away from it; -1 if this takes more than 60 steps, or if a step is not defined. */
export function basin(x, y) {
  for (let n = 0; ; n++) {
    if ((x - 1) ** 2 + y * y < 1e-6) return [0, n];
    if ((x + 0.5) ** 2 + (y - Math.sqrt(0.75)) ** 2 < 1e-6) return [1, n];
    if ((x + 0.5) ** 2 + (y + Math.sqrt(0.75)) ** 2 < 1e-6) return [2, n];
    if (n === 60) return [-1, n];
    const x2 = x * x - y * y, y2 = 2 * x * y, q = 3 * (x2 * x2 + y2 * y2);
    if (q === 0) return [-1, n];
    // z - (z³ - 1)/(3z²) = (2z + 1/z²)/3
    [x, y] = [(2 * x) / 3 + x2 / q, (2 * y) / 3 - y2 / q];
  }
}
