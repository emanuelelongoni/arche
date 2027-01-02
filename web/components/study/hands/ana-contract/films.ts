// Films x(t) for 0 <= t <= END, given at N + 1 times, and laws x' = F(x).

export const [N, END] = [400, 2];
export type Film = number[];
export const time = (i: number) => (i / N) * END;
export interface Law {
  name: string;
  F: (x: number) => number;
  /** The first picture. */
  p: number;
  /** The true film, if there is only one. */
  real: ((t: number) => number) | null;
}
export const LAWS: Law[] = [
  { name: "tea, x′ = −x", F: (x) => -x, p: 1, real: (t) => Math.exp(-t) },
  { name: "x′ = x", F: (x) => x, p: 1, real: Math.exp },
  { name: "the backward bucket, h′ = 2√h", F: (h) => 2 * Math.sqrt(Math.abs(h)), p: 0, real: null },
];
/** Looks the speeds up in the film, and runs with them from p. */
export function correct({ F, p }: Law, x: Film): Film {
  const out = [p];
  for (let i = 1; i <= N; i++) out.push(out[i - 1] + ((F(x[i - 1]) + F(x[i])) / 2) * (END / N));
  return out;
}
/** A film that goes straight between values at evenly spaced times. */
export function drawn(knots: number[]): Film {
  const n = knots.length - 1;
  return Array.from({ length: N + 1 }, (_, i) => {
    const at = (i / N) * n;
    const k = Math.min(n - 1, Math.floor(at));
    return knots[k] + (at - k) * (knots[k + 1] - knots[k]);
  });
}
export const gap = (x: Film, y: Film) => x.reduce((m, v, i) => Math.max(m, Math.abs(v - y[i])), 0);
/** How long a film with these values, none of them negative, stays at 0: the corrections of the backward bucket lead to (t - c)² from there on. */
export function wait(knots: number[]): number {
  const k = knots.findIndex((v) => v !== 0);
  return k < 0 ? Infinity : (Math.max(0, k - 1) / (knots.length - 1)) * END;
}
export const filling = (c: number) => (t: number) => (t > c ? (t - c) ** 2 : 0);
