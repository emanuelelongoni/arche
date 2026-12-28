/** A polygon over the interval from 0 to 1 with corners in equal steps, and two polynomials that imitate it. */
export function polygon(heights: number[], x: number) {
  const m = heights.length - 1;
  const i = Math.min(m - 1, Math.max(0, Math.floor(x * m)));
  return heights[i] + (heights[i + 1] - heights[i]) * (x * m - i);
}

/** The polynomial of degree less than m through m points of the polygon in equal steps, by the barycentric formula. */
export function through(heights: number[], m: number) {
  if (m === 1) return () => polygon(heights, 0);
  const at = Array.from({ length: m }, (_, j) => j / (m - 1));
  const value = at.map((t) => polygon(heights, t));
  const w = [1];
  for (let j = 1; j < m; j++) w.push((-w[j - 1] * (m - j)) / j);
  return (x: number) => {
    let above = 0;
    let below = 0;
    for (let j = 0; j < m; j++) {
      const d = x - at[j];
      if (Math.abs(d) < 1e-12) return value[j];
      above += (w[j] / d) * value[j];
      below += w[j] / d;
    }
    return above / below;
  };
}

/** The chances for 0, ..., n heads in n tosses, if heads have the chance x. */
export function chances(n: number, x: number) {
  if (x <= 0 || x >= 1) return Array.from({ length: n + 1 }, (_, k) => (k === (x <= 0 ? 0 : n) ? 1 : 0));
  // From the likeliest number of heads outwards, so that nothing becomes too small to be calculated with.
  const top = Math.min(n, Math.floor((n + 1) * x));
  const p = new Array<number>(n + 1).fill(0);
  p[top] = 1;
  for (let k = top; k < n; k++) p[k + 1] = (p[k] * (n - k) * x) / ((k + 1) * (1 - x));
  for (let k = top; k > 0; k--) p[k - 1] = (p[k] * k * (1 - x)) / ((n - k + 1) * x);
  const all = p.reduce((s, v) => s + v, 0);
  return p.map((v) => v / all);
}
/** The average payment after n tosses, if the share of heads pays the height of the polygon over it. */
export const average = (heights: number[], n: number) => (x: number) => chances(n, x).reduce((s, p, k) => s + (p ? p * polygon(heights, k / n) : 0), 0);

/** The greatest gap between the polygon and an imitation, found at so many points, and where it is. */
export function greatestGap(heights: number[], p: (x: number) => number, parts = 480) {
  let [gap, at] = [0, 0];
  for (let i = 0; i <= parts; i++) {
    const g = Math.abs(p(i / parts) - polygon(heights, i / parts));
    if (g > gap) [gap, at] = [g, i / parts];
  }
  return { gap, at };
}
