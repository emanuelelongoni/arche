// Functions with the period 1 that the reader draws: thirteen heights at 0, 1/12, …, 1, joined by straight lines.
// The last height is the value that is reached from the left at 1. If it differs from the first, the function jumps there.

export type Heights = number[];
export type Complex = [number, number];
export const NODES = 12;
const TAU = 2 * Math.PI;

export const jump = (h: Heights) => h[0] - h[NODES];
export const value = (h: Heights, x: number) => {
  const u = (x - Math.floor(x)) * NODES;
  const j = Math.min(NODES - 1, Math.floor(u));
  return h[j] + (h[j + 1] - h[j]) * (u - j);
};
export const mean = (h: Heights) => h.slice(0, NODES).reduce((s, v, j) => s + (v + h[j + 1]) / 2, 0) / NODES;
export const meanSquare = (h: Heights) => h.slice(0, NODES).reduce((s, v, j) => s + (v * v + v * h[j + 1] + h[j + 1] * h[j + 1]) / 3, 0) / NODES;

/** The share of the wave e_n, exactly: integration by parts leaves the jump and the changes of the slope. */
export function share(h: Heights, n: number): Complex {
  if (!n) return [mean(h), 0];
  let [re, im] = [0, 0];
  for (let j = 0; j < NODES; j++) {
    const before = h[(j + NODES - 1) % NODES + 1] - h[(j + NODES - 1) % NODES];
    const bend = NODES * (h[j + 1] - h[j] - before);
    const a = (-TAU * n * j) / NODES;
    re += bend * Math.cos(a);
    im += bend * Math.sin(a);
  }
  const w = TAU * n;
  // jump/(iw) + (re + i im)/(iw)^2
  return [-re / (w * w), -jump(h) / w - im / (w * w)];
}
export const shares = (h: Heights, upTo: number) => Array.from({ length: upTo + 1 }, (_, n) => share(h, n));
export const size = ([a, b]: Complex) => Math.hypot(a, b);

/** The sum of the waves from -N to N, each with its share and a factor. The function is real, so n and -n are taken together. */
export const sum = (c: Complex[], x: number, factor: (n: number) => number = () => 1) => c.reduce((s, [a, b], n) => s + (n ? 2 : 1) * factor(n) * (a * Math.cos(TAU * n * x) - b * Math.sin(TAU * n * x)), 0);
/** What the waves up to N have of the mean square. */
export const caught = (c: Complex[]) => c.reduce((s, z, n) => s + (n ? 2 : 1) * (z[0] ** 2 + z[1] ** 2), 0);
/** The factors of the averages of S_0, …, S_(N-1). */
export const fejer = (N: number) => (n: number) => Math.max(0, 1 - n / N);

/** The largest value that the sum up to N, with its last share multiplied by t, can have for any heights between -1 and 1. */
export function highest(N: number, t: number) {
  const hat = shares(Array.from({ length: NODES + 1 }, (_, j) => (j % NODES ? 0 : 1)), N);
  const one = Array.from({ length: 240 }, (_, i) => Math.abs(sum(hat, i / 240, (n) => (n === N ? t : 1))));
  const step = 240 / NODES;
  return Math.max(...Array.from({ length: step }, (_, i) => Array.from({ length: NODES }, (_, j) => one[i + j * step]).reduce((s, v) => s + v, 0)));
}

export const constant = (h: Heights) => h.every((v) => v === h[0]);

/** The saw 1/2 - x between 0 and 1, its sum of N waves, and the average of the first N sums. */
export const saw = (x: number) => (Number.isInteger(x) ? 0 : 0.5 - (x - Math.floor(x)));
export function sawSum(N: number, x: number, averages = false) {
  let s = 0;
  for (let k = 1; k <= N; k++) s += ((averages ? 1 - k / N : 1) * Math.sin(TAU * k * x)) / (Math.PI * k);
  return s;
}
/** Where a sum of the saw is largest, and how high. The slope of the sum itself is first 0 at 1/(2N + 2). The averages are searched, and every top that the search meets is then found exactly. */
export function sawTop(N: number, averages = false): [number, number] {
  if (N === 1 && averages) return [0, 0];
  const at = (x: number) => sawSum(N, x, averages);
  if (!averages) return [1 / (2 * N + 2), at(1 / (2 * N + 2))];
  const step = 0.5 / 400;
  const y = Array.from({ length: 401 }, (_, i) => at(i * step));
  let best: [number, number] = [0, 0];
  for (let i = 1; i < 400; i++) {
    if (y[i] < y[i - 1] || y[i] < y[i + 1]) continue;
    let [a, b] = [(i - 1) * step, (i + 1) * step];
    for (let k = 0; k < 24; k++) {
      const third = (b - a) / 3;
      if (at(a + third) < at(b - third)) a += third;
      else b -= third;
    }
    const x = (a + b) / 2;
    if (at(x) > best[1]) best = [x, at(x)];
  }
  return best;
}
