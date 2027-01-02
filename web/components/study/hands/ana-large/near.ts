// The numbers behind the tools of the readings on integrals with one large number in them.

export type P = [number, number];

/** Simpson's rule with 2m pieces. */
export const area = (f: (x: number) => number, a: number, b: number, m = 400) => {
  const h = (b - a) / (2 * m);
  let s = f(a) + f(b);
  for (let i = 1; i < 2 * m; i++) s += (i % 2 ? 4 : 2) * f(a + i * h);
  return (s * h) / 3;
};

/** The share of the light under a needle after k copies, if a lamp `wide` times as wide has the height `high`. */
export const needle = (k: number, wide: number, high: number) => 1 / (1 + wide * high ** (2 ** k));

/** Seen from x, in the unit 1/x: the bell curve to the right of x, and how far the average lies beyond x. */
export const beyond = (x: number) => {
  const f = (s: number) => Math.exp(-s - (s * s) / (2 * x * x));
  const all = area(f, 0, 40);
  return { f, all, mean: area((s) => s * f(s), 0, 40) / all };
};

/** The sums of 1/λ − 1/λ² + 2/λ³ − 6/λ⁴ + …, and the integral of e^{−λt}/(1 + t) that they aim at. */
export const sums = (lam: number, n: number) => {
  let term = 1 / lam;
  let sum = 0;
  return Array.from({ length: n }, (_, k) => {
    sum += term;
    term *= -(k + 1) / lam;
    return sum;
  });
};
export const goal = (lam: number) => area((s) => Math.exp(-s) / (lam + s), 0, 40, 6000);

/** A soft switch: 0 up to 1, and 1 from 2 on. */
export const soft = (s: number) => {
  const e = (t: number) => (t > 0 ? Math.exp(-1 / t) : 0);
  return e(s - 1) / (e(s - 1) + e(2 - s));
};
/** The terms k!·λ^{−k}, and how far each is switched on. */
export const late = (lam: number, n = 9) => {
  let fact = 1;
  return Array.from({ length: n }, (_, k) => {
    if (k) fact *= k;
    return { term: fact / lam ** k, from: k + 1 + 2 ** k * fact, on: soft(lam / (k + 1 + 2 ** k * fact)) };
  });
};

/** Of all pictures with n guests, the share of those with k pairs, for k = 0, 1, … */
export const pairs = (n: number) => {
  const w = [1];
  for (let k = 1; 2 * k <= n; k++) w.push((w[k - 1] * (n - 2 * k + 2) * (n - 2 * k + 1)) / (2 * k));
  const all = w.reduce((a, b) => a + b);
  return w.map((v) => v / all);
};

/** A walk with the speed `size` in the direction `phase`. */
export const walk = (phase: (t: number) => number, size: (t: number) => number, a: number, b: number, n: number): P[] => {
  const h = (b - a) / n;
  const out: P[] = [[0, 0]];
  let [x, y] = [0, 0];
  for (let i = 0; i < n; i++) {
    const t = a + (i + 0.5) * h;
    x += h * size(t) * Math.cos(phase(t));
    y += h * size(t) * Math.sin(phase(t));
    out.push([x, y]);
  }
  return out;
};
export const bump = (t: number) => (Math.abs(t) < 3 ? Math.exp(1 - 1 / (1 - (t * t) / 9)) : 0);

/** A drive in which the time spent on the direction θ is slow(θ) for each unit of turning. */
export const drive = (slow: (th: number) => number, turns: number, each = 120): P[] => {
  const h = (2 * Math.PI) / each;
  const out: P[] = [[0, 0]];
  let [x, y] = [0, 0];
  for (let i = 0; i < turns * each; i++) {
    const th = (i + 0.5) * h;
    x += h * slow(th) * Math.cos(th);
    y += h * slow(th) * Math.sin(th);
    out.push([x, y]);
  }
  return out;
};

/** The number (1/z + 1 + z)ⁿ/3ⁿ at z = r·e^{iθ}: its size and its real part. */
export const pass = (r: number, th: number, n: number) => {
  const x = (1 + (r + 1 / r) * Math.cos(th)) / 3;
  const y = ((r - 1 / r) * Math.sin(th)) / 3;
  const size = Math.hypot(x, y) ** n;
  return { size, real: size * Math.cos(n * Math.atan2(y, x)) };
};
/** The share of the ways of n steps −1, 0, 1 that end at the start. */
export const home = (n: number) => {
  let w = [1];
  for (let i = 0; i < n; i++) {
    const at = (j: number) => w[j] ?? 0;
    w = Array.from({ length: w.length + 2 }, (_, j) => (at(j) + at(j - 1) + at(j - 2)) / 3);
  }
  return w[n];
};

/** Airy's function by its power series, good for −9 ≤ x ≤ 4. */
export const airy = (x: number) => {
  let [f, g, s, t] = [1, x, 1, x];
  for (let k = 1; k < 90; k++) {
    s *= x ** 3 / ((3 * k - 1) * (3 * k));
    t *= x ** 3 / (3 * k * (3 * k + 1));
    f += s;
    g += t;
  }
  return 0.3550280538878172 * f - 0.2588194037928068 * g;
};
export const light = (x: number) => Math.cos((2 / 3) * (-x) ** 1.5 - Math.PI / 4) / (Math.sqrt(Math.PI) * (-x) ** 0.25);
export const shadow = (x: number) => Math.exp((-2 / 3) * x ** 1.5) / (2 * Math.sqrt(Math.PI) * x ** 0.25);

const smooth = (t: number) => t * t * (3 - 2 * t);
/** The same with two derivatives that are 0 at both ends, so that a rest can follow smoothly. */
const smoother = (t: number) => t ** 3 * (10 - 15 * t + 6 * t * t);
/** How the frequency goes up from 1 to 2. Its average is 1.5 for each hand. */
export const HANDS: [string, (t: number) => number][] = [
  ["evenly", (t) => 1 + smooth(t)],
  ["with a rest in the middle", (t) => 1.5 + (t < 0.4 ? smoother(t / 0.4) - 1 : t > 0.6 ? smoother((t - 0.6) / 0.4) : 0) / 2],
  ["at one blow", (t) => (t < 0.5 ? 1 : 2)],
];
/** The string while the peg is turned during `swings` swings, from the phase `start` on. The width at the beginning is 1. */
export const string = (hand: (t: number) => number, swings: number, start: number, n = 4000) => {
  const lam = (2 * Math.PI * swings) / 1.5;
  let [u, v] = [Math.cos(start), -Math.sin(start)];
  const out = [u];
  for (let i = 0; i < n; i++) {
    // On so short a time the frequency is taken as constant. Here v is the speed divided by λ.
    const w = hand((i + 0.5) / n);
    const [c, s] = [Math.cos((lam * w) / n), Math.sin((lam * w) / n)];
    [u, v] = [u * c + (v / w) * s, v * c - u * w * s];
    out.push(u);
  }
  return { way: out, energy: v * v + 4 * u * u, width: Math.sqrt(v * v / 4 + u * u) };
};
