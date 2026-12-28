// The mathematics of the pieces, without a page.
export const range = (n) => Array.from({ length: n }, (_, i) => i);
export const sum = (l) => l.reduce((a, b) => a + b, 0);
export const dot = (a, b) => sum(a.map((x, i) => x * b[i]));
/** Random numbers in (0, 1] from a seed. */
export const dice = (seed) => () => {
  seed = (seed + 0x6d2b79f5) | 0;
  let t = Math.imul(seed ^ (seed >>> 15), 1 | seed);
  t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
  return (((t ^ (t >>> 14)) >>> 0) + 1) / 4294967296;
};
/** A normal random number with the mean 0 and the mean square 1. */
export const normal = (u) => Math.sqrt(-2 * Math.log(u())) * Math.cos(2 * Math.PI * u());

/** Arrows of length 1, perpendicular to each other, that span what `list` spans. */
export const frame = (list) => {
  const got = [];
  for (const v of list) {
    let w = v;
    for (let twice = 0; twice < 2; twice++) for (const e of got) w = w.map((x, i, all) => x - dot(all, e) * e[i]);
    const l = Math.sqrt(dot(w, w));
    if (l > 1e-9 * (1 + Math.sqrt(dot(v, v)))) got.push(w.map((x) => x / l));
  }
  return got;
};
export const shadow = (y, axes) => axes.reduce((s, e) => ((c) => s.map((x, i) => x + c * e[i]))(dot(y, e)), y.map(() => 0));
/** The typical error of each unknown, in units of one measurement; Infinity if it cannot be told. `columns` is the plan. */
export const errors = (columns) =>
  columns.map((x, j) => {
    const p = shadow(x, frame(columns.filter((_, i) => i !== j))), l = Math.sqrt(sum(x.map((v, i) => (v - p[i]) ** 2)));
    return l < 1e-9 ? Infinity : 1 / l;
  });

// Three weighings a, b, a + b: all lists that are right on average for a
export const listOf = (t) => [1 - t, -t, t];
export const lengthOf = (w) => Math.sqrt(dot(w, w));

// A line through six places
/** Typical error of the height at x for measurements at the places; Infinity if all places are the same. */
export const band = (places, x) => {
  const n = places.length, m = sum(places) / n, X = sum(places.map((p) => (p - m) ** 2));
  return X < 1e-9 ? (Math.abs(x - m) < 1e-9 ? 1 / Math.sqrt(n) : Infinity) : Math.sqrt(1 / n + (x - m) ** 2 / X);
};
export const slopeError = (places) => ((m) => ((X) => (X < 1e-9 ? Infinity : 1 / Math.sqrt(X)))(sum(places.map((p) => (p - m) ** 2))))(sum(places) / places.length);

// Darts: three laws with the mean 0 and the mean square 1
export const laws = {
  normal,
  flat: (u) => Math.sqrt(3) * (2 * u() - 1),
  spiked: (u) => (u() < 0.5 ? -1 : 1) * -Math.log(u()) * Math.SQRT1_2,
};
export const turn = ([x, y], a) => [x * Math.cos(a) + y * Math.sin(a), y * Math.cos(a) - x * Math.sin(a)];
/** Typical size of the second coordinate for the darts whose first one is small, and for those whose first one is large. */
export const compare = (darts) => {
  const typical = (l) => Math.sqrt(sum(l.map(([, y]) => y * y)) / l.length);
  return [typical(darts.filter(([x]) => Math.abs(x) < 0.5)), typical(darts.filter(([x]) => Math.abs(x) > 1.6))];
};

// A curve through nine points
export const PLACES = range(9).map((i) => (i - 4) / 4);
export const truth = (x) => 1.1 * x * x + 0.9 * x - 0.35;
export const NOISE = 0.3;
const axes = frame(range(9).map((k) => PLACES.map((x) => x ** k)));
export const measure = (u) => PLACES.map((x) => truth(x) + NOISE * normal(u));
/** The heights at the nine places of the best curve with r terms. */
export const fitted = (y, r) => shadow(y, axes.slice(0, r));
/** The height at x of the curve of degree at most 8 with the given heights at the nine places. */
export const curve = (heights, x) => sum(PLACES.map((p, i) => heights[i] * PLACES.reduce((m, q, j) => (j === i ? m : (m * (x - q)) / (p - q)), 1)));
export const distance2 = (a, b) => sum(a.map((x, i) => (x - b[i]) ** 2));
/** Mean squared distance of a fixed list from new measurements. */
export const newError = (heights) => distance2(heights, PLACES.map(truth)) + 9 * NOISE ** 2;

// Strangers
/** Mean squared errors over `people` repetitions: [the results as they are, shrunk], in total and for the first number alone. The first true number is `far`, the others are 0. */
export const strangers = (d, far, people, u) => {
  let raw = 0, short = 0, raw1 = 0, short1 = 0;
  for (let k = 0; k < people; k++) {
    const y = range(d).map((i) => (i ? 0 : far) + normal(u)), f = 1 - (d - 2) / dot(y, y);
    y.forEach((v, i) => {
      const m = i ? 0 : far, a = (v - m) ** 2, b = (f * v - m) ** 2;
      raw += a;
      short += b;
      if (!i) (raw1 += a), (short1 += b);
    });
  }
  return { raw: raw / people, short: short / people, raw1: raw1 / people, short1: short1 / people };
};

/** What is left of a creeping error t^k, for a row of signs. */
export const left = (signs, k) => sum(signs.map((s, i) => s * (i + 1) ** k));
