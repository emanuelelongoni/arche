// Taylor polynomials whose centre walks from 0 to a place x, and the error of each guess at x.

/** The function and all its derivatives: d(k, t) is the k-th derivative at t. */
export type Smooth = { name: string; d: (k: number, t: number) => number; low: number; high: number };

/** The k-th derivative of e^(-1/t^2) is P(1/t) e^(-1/t^2) for a polynomial P; from P comes 2u^3 P - u^2 P'. */
const FLAT: number[][] = [[1]];
export function flat(k: number, t: number): number {
  while (FLAT.length <= k) {
    const p = FLAT.at(-1)!;
    const q: number[] = Array(p.length + 3).fill(0);
    p.forEach((c, i) => {
      q[i + 3] += 2 * c;
      if (i) q[i + 1] -= i * c;
    });
    FLAT.push(q);
  }
  // Closer to 0 than this every derivative used here is below 1e-100.
  if (Math.abs(t) < 0.05) return 0;
  const u = 1 / t;
  return FLAT[k].reduceRight((s, c) => s * u + c, 0) * Math.exp(-u * u);
}

export const SMOOTH: Smooth[] = [
  { name: "sin x", low: -2.2, high: 2.2, d: (k, t) => [Math.sin(t), Math.cos(t), -Math.sin(t), -Math.cos(t)][k % 4] },
  { name: "eˣ", low: -6, high: 21, d: (_, t) => Math.exp(t) },
  { name: "x³/3 − x", low: -7, high: 7, d: (k, t) => [(t * t * t) / 3 - t, t * t - 1, 2 * t, 2][k] ?? 0 },
  { name: "e^(−1/x²)", low: -0.8, high: 1.5, d: flat },
];

/** The value at x of the polynomial of degree n with the centre t. */
export function guess(s: Smooth, n: number, t: number, x: number): number {
  let sum = 0;
  let power = 1;
  for (let k = 0; k <= n; k++) {
    sum += s.d(k, t) * power;
    power *= (x - t) / (k + 1);
  }
  return sum;
}

export const error = (s: Smooth, n: number, t: number, x: number) => s.d(0, x) - guess(s, n, t, x);

/**
 * The places strictly between 0 and x where the next derivative, of the order n + 1, changes its sign.
 * There, and only there, the error turns round. "never" if that derivative is 0 on the whole way.
 */
export function turns(s: Smooth, n: number, x: number): number[] | "never" {
  const N = 1999;
  const next = (r: number) => s.d(n + 1, r * x);
  const found: number[] = [];
  let last: [number, number] | null = null;
  for (let i = 1; i < N; i++) {
    const r = i / N;
    const v = next(r);
    if (v === 0) continue;
    if (last && Math.sign(v) !== Math.sign(last[1])) {
      let [a, b] = [last[0], r];
      for (let j = 0; j < 40; j++) {
        const m = (a + b) / 2;
        if (Math.sign(next(m)) === Math.sign(v)) b = m;
        else a = m;
      }
      found.push(((a + b) / 2) * x);
    }
    last = [r, v];
  }
  return last ? found : "never";
}
