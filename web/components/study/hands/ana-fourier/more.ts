// Curves made of circular motions, the block Q_n and its cut, weighing with chosen weights, and intervals that run round a circle.

const TAU = 2 * Math.PI;

/** The motions r_n e^(2πinx), each with a real size: the point at the time x. */
export const place = (r: [number, number][], x: number): [number, number] => r.reduce<[number, number]>(([a, b], [n, c]) => [a + c * Math.cos(TAU * n * x), b + c * Math.sin(TAU * n * x)], [0, 0]);
/** The length of the curve, by the trapezoid rule for its speed, and its area with signs. */
export function measures(r: [number, number][]) {
  const steps = 4000;
  let L = 0;
  for (let i = 0; i < steps; i++) {
    const [a, b] = place(r.map(([n, c]) => [n, TAU * n * c]), i / steps);
    L += Math.hypot(a, b) / steps;
  }
  return { L, A: Math.PI * r.reduce((s, [n, c]) => s + n * c * c, 0) };
}

/** The share of e_m in Q_n: 1/k at 2n - k, and -1/k at 2n + k. */
export const block = (n: number, m: number) => (m === 2 * n || Math.abs(m - 2 * n) > n ? 0 : 1 / (2 * n - m));
/** The size of the partial sum S_N of Q_n at x. */
export function cut(n: number, N: number, x: number) {
  let [a, b] = [0, 0];
  for (let m = n; m <= Math.min(N, 3 * n); m++) {
    const c = block(n, m);
    a += c * Math.cos(TAU * m * x);
    b += c * Math.sin(TAU * m * x);
  }
  return Math.hypot(a, b);
}

/** All ways to weigh m: for each weight 1 (against the goods), -1 (beside them) or 0 (in the box). */
export const ways = (weights: number[], m: number): number[][] =>
  weights.length
    ? [1, 0, -1].flatMap((s) => ways(weights.slice(0, -1), m - s * weights[weights.length - 1]).map((w) => [...w, s]))
    : m === 0
      ? [[]]
      : [];
export const used = (w: number[]) => w.filter(Boolean).length;

/** Which of the first K intervals contain x, if each begins on the circle where the one before has ended. */
export function hits(length: (k: number) => number, x: number, K: number) {
  const found: number[] = [];
  let start = 0;
  for (let k = 1; k <= K; k++) {
    const l = length(k);
    if (l >= 1 || (x - start + 1) % 1 < l) found.push(k);
    start = (start + l) % 1;
  }
  return { found, start, last: length(K) };
}
