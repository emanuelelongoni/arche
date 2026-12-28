/** A string between 0 and 1 with −u″ = f: some loads with their true shapes, all 0 at both ends. */
export const LOADS: { name: string; f: (x: number) => number; u: (x: number) => number }[] = [
  { name: "An even load", f: () => 1, u: (x) => (x * (1 - x)) / 2 },
  { name: "More on the right", f: (x) => 2 * x, u: (x) => (x - x ** 3) / 3 },
  { name: "Mostly on the left", f: (x) => 20 * x * (1 - x) ** 3, u: (x) => 20 * (x / 30 - x ** 3 / 6 + x ** 4 / 4 - (3 * x ** 5) / 20 + x ** 6 / 30) },
  { name: "Up and down", f: (x) => 6 * Math.sin(2 * Math.PI * x), u: (x) => (6 * Math.sin(2 * Math.PI * x)) / (4 * Math.PI ** 2) },
];

/** The value at x of the polygon through the points (at[i], v[i]). */
export function polygon(at: number[], v: number[], x: number) {
  let i = 1;
  while (i < at.length - 1 && x > at[i]) i++;
  return v[i - 1] + ((x - at[i - 1]) / (at[i] - at[i - 1])) * (v[i] - v[i - 1]);
}

/** The calculated heights at the inner corners, from the equations of the tents: slopes against slopes, and the load on each tent. */
export function calculated(f: (x: number) => number, at: number[]) {
  const m = at.length - 1;
  const load = Array.from({ length: m + 1 }, (_, i) => {
    if (i === 0 || i === m) return 0;
    let s = 0;
    for (const [a, b, up] of [[at[i - 1], at[i], true], [at[i], at[i + 1], false]] as [number, number, boolean][]) {
      const K = 60;
      for (let k = 0; k <= K; k++) {
        const t = k / K;
        s += ((k === 0 || k === K ? 1 : k % 2 ? 4 : 2) * (b - a) * f(a + t * (b - a)) * (up ? t : 1 - t)) / (3 * K);
      }
    }
    return s;
  });
  // Elimination from the left to the right and back.
  const [c, d] = [[0], [0]];
  for (let i = 1; i < m; i++) {
    const [l, r] = [1 / (at[i] - at[i - 1]), 1 / (at[i + 1] - at[i])];
    const p = l + r - l * c[i - 1];
    c[i] = r / p;
    d[i] = (load[i] + l * d[i - 1]) / p;
  }
  const U = Array<number>(m + 1).fill(0);
  for (let i = m - 1; i > 0; i--) U[i] = d[i] + c[i] * U[i + 1];
  return U;
}

/** −εu″ + u′ = 1 with u = 0 at both ends: the true height, and the calculated heights with m equal pieces. */
export const river = (e: number, x: number) => x - (Math.exp((x - 1) / e) - Math.exp(-1 / e)) / (1 - Math.exp(-1 / e));
export function riverPieces(e: number, m: number) {
  const h = 1 / m;
  if (Math.abs(h - 2 * e) < 1e-12) return Array.from({ length: m + 1 }, (_, j) => (j < m ? j * h : 0));
  const q = (2 * e + h) / (2 * e - h);
  return Array.from({ length: m + 1 }, (_, j) => j * h - (q ** (j - m) - q ** -m) / (1 - q ** -m));
}

/** The shape of the unloaded string under one push at y. */
export const finger = (y: number) => (x: number) => (x <= y ? (1 - y) * x : y * (1 - x));

/** The root of the integral of (g′ − p′)², where p is the polygon through (at[i], v[i]) and slopes are taken over short pieces. If `straight`, g is straight between the corners too. */
export function slopeDistance(g: (x: number) => number, at: number[], v: number[], straight = false) {
  let s = 0;
  const K = straight ? 1 : 80;
  for (let i = 1; i < at.length; i++) {
    const [a, b] = [at[i - 1], at[i]];
    if (b - a < 1e-12) continue;
    const p = (v[i] - v[i - 1]) / (b - a);
    const d = (b - a) / K;
    for (let k = 0; k < K; k++) s += ((g(a + (k + 1) * d) - g(a + k * d)) / d - p) ** 2 * d;
  }
  return Math.sqrt(s);
}
