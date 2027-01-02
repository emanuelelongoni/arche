// The mathematics behind the pieces, without a page, so that check.mjs can test it.
export const range = (n) => Array.from({ length: n }, (_, i) => i);
export const TAU = 2 * Math.PI;

/** Rulers: all distances between two marks, sorted; the strength of the wave xi. */
export const distances = (a) => a.flatMap((x, i) => a.slice(0, i).map((y) => Math.abs(x - y))).sort((p, q) => p - q);
export function strength(a, xi) {
  let c = 0, s = 0;
  for (const x of a) (c += Math.cos(TAU * x * xi)), (s += Math.sin(TAU * x * xi));
  return c * c + s * s;
}
export const TWINS = [[0, 1, 4, 10, 12, 17], [0, 1, 8, 11, 13, 17]];

/** sin(πx)/(πx). */
export const S = (x) => (Math.abs(x) < 1e-9 ? 1 : Math.sin(Math.PI * x) / (Math.PI * x));
/** The strength behind n equal slits of the width w at the distance s, as a share of the middle. */
export const slits = (n, w, s, xi) => S(w * xi) ** 2 * (strength(range(n).map((k) => k * s), xi) / (n * n));

/** Corners of a regular polygon with 2n sides; full if the number is even. */
export const corners = (n) => range(2 * n).map((k) => [Math.cos((Math.PI * (k + 0.5)) / n), Math.sin((Math.PI * (k + 0.5)) / n)]);
/** The places of the shadow when the rays come in the direction a. */
export const shadow = (pts, a) => pts.map(([x, y]) => -x * Math.sin(a) + y * Math.cos(a));
/** Do two lists of places agree? */
export const same = (p, q, e = 1e-6) => { const a = [...p].sort((x, y) => x - y), b = [...q].sort((x, y) => x - y); return a.length === b.length && a.every((v, i) => Math.abs(v - b[i]) < e); };

/** The golden row and its light. */
export const AL = (Math.sqrt(5) - 1) / 2;
export const golden = (n) => n + AL * Math.floor(n * AL + 1e-12);
/** A row of n places: "even", "golden", "dice" (steps 1 and 2, always the same throws). */
export function row(kind, n) {
  if (kind === "even") return range(n);
  if (kind === "golden") return range(n).map(golden);
  let x = 0, seed = 12345; const out = [];
  for (let i = 0; i < n; i++) { out.push(x); seed = (seed * 48271) % 2147483647; x += seed / 2147483647 < 0.5 ? 1 : 2; }
  return out;
}
/** Where the golden row is bright: [xi, strength] for whole a, b. */
export const spot = (a, b) => [(a + b * AL) / (1 + AL * AL), S((a * AL - b) / (1 + AL * AL)) ** 2];

/** Darts: the density of the sum of throws at |t| ≤ 1/(2m), m in ms, on a grid from -1 to 1 with the step 2/N. */
export function darts(ms, N = 2400) {
  const h = 2 / N, at = (i) => -1 + i * h;
  let f = range(N + 1).map((i) => (Math.abs(at(i)) <= 1 / (2 * ms[0]) + 1e-12 ? ms[0] : 0));
  for (const m of ms.slice(1)) {
    const sum = [0]; for (let i = 0; i < N; i++) sum.push(sum[i] + (h * (f[i] + f[i + 1])) / 2);
    const F = (t) => { const p = Math.min(N, Math.max(0, (t + 1) / h)), i = Math.min(N - 1, Math.floor(p)); return sum[i] + (p - i) * (sum[i + 1] - sum[i]); };
    f = range(N + 1).map((i) => m * (F(at(i) + 1 / (2 * m)) - F(at(i) - 1 / (2 * m))));
  }
  return f.map((v, i) => [at(i), v]);
}
/** The largest possible |T| times 2. */
export const reach = (ms) => ms.reduce((s, m) => s + 1 / m, 0);
/** The integral: the probability that |T| < 1/2, as long as only the outermost corner sticks out. */
export const inside = (ms) => { const e = (reach(ms) - 1) / 2; if (e <= 0) return 1; let v = 2; ms.forEach((m, i) => (v *= (e * m) / (i + 1))); return 1 - v; };
