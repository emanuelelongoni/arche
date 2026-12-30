/** Matrices without negative entries: a row of rows. `m[i][j]` says how much of j enters i. */
export type M = readonly (readonly number[])[];
export type V = readonly number[];

export const times = (m: M, x: V): number[] => m.map((r) => r.reduce((s, a, j) => s + a * x[j], 0));
export const sum = (x: V) => x.reduce((a, b) => a + b, 0);
export const shares = (x: V) => { const s = sum(x); return x.map((a) => a / s); };
/** The first k+1 vectors x, Ax, A²x, … */
export function orbit(m: M, x: V, k: number): number[][] {
  const out = [[...x]];
  while (out.length <= k) out.push(times(m, out.at(-1)!));
  return out;
}
/** The ratios of the coordinates of Ax and x. */
export const ratios = (m: M, x: V) => times(m, x).map((a, i) => a / x[i]);
/** The Perron number of an irreducible matrix, by repetition with I + A, which forgets the start. */
export function perron(m: M): number {
  let x: number[] = m.map(() => 1);
  for (let k = 0; k < 4000; k++) {
    const y = times(m, x), r = y.map((a, i) => a / x[i]);
    if (Math.max(...r) - Math.min(...r) < 1e-12) break;
    x = shares(y.map((a, i) => a + x[i]));
  }
  return sum(times(m, x)) / sum(x);
}

/** Which entries of a power are positive. Arrows go from j to i. */
export type Pattern = readonly (readonly boolean[])[];
export const next = (a: Pattern, b: Pattern): boolean[][] => a.map((r) => b[0].map((_, j) => r.some((x, k) => x && b[k][j])));
export function power(a: Pattern, k: number): Pattern { let b = a; for (let i = 1; i < k; i++) b = next(a, b); return b; }
const gcd = (a: number, b: number): number => (b ? gcd(b, a % b) : a);
/** Whether every place is reached from every other, the period, and the first power without zeros. */
export function reach(a: Pattern) {
  const n = a.length, seen = a.map((r) => r.map(() => false));
  let b = a, period = 0, first = 0;
  for (let k = 1; k <= (n - 1) ** 2 + 1 + n; k++) {
    if (k > 1) b = next(a, b);
    b.forEach((r, i) => r.forEach((x, j) => { if (x) { seen[i][j] = true; if (i === j) period = gcd(k, period); } }));
    if (!first && b.every((r) => r.every(Boolean))) first = k;
  }
  return { all: seen.every((r) => r.every(Boolean)), period, first };
}

/** One step of the readers: a share c follows a link, the others open any page. Pages without links count as linked to all. */
export function read(links: Pattern, c: number, r: V): number[] {
  const n = r.length, out = r.map(() => (1 - c) / n);
  links.forEach((to, i) => {
    const k = to.filter(Boolean).length;
    to.forEach((x, j) => { if (!k) out[j] += (c * r[i]) / n; else if (x) out[j] += (c * r[i]) / k; });
  });
  return out;
}

/** Departures: each place waits for the greatest sum of a departure and a trip. */
export const wait = (b: M, x: V): number[] => b.map((r) => Math.max(...r.map((t, j) => t + x[j])));
