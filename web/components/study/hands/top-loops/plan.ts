/** The two times of change at the height t, from (αβ)γ at 0 to α(βγ) at 1. */
export const changes = (t: number): [number, number] => [0.25 + t / 4, 0.5 + t / 4];

/** At the time s: which of the three loops one is on, and which part of it is done. */
export function place(s: number, t: number): { loop: 0 | 1 | 2; done: number } {
  const [a, b] = changes(t);
  if (s <= a) return { loop: 0, done: s / a };
  if (s <= b) return { loop: 1, done: (s - a) / (b - a) };
  return { loop: 2, done: (s - b) / (1 - b) };
}
