/** Laws of a force that depends on the place alone, for the mass 1. */
export const LAWS = {
  ball: { name: "a ball in the air", force: () => -1, words: "it is pulled down, equally strongly everywhere" },
  spring: { name: "a spring", force: (x: number) => -x, words: "the pull goes back to the middle, and grows with the distance" },
  hill: { name: "a hilltop", force: (x: number) => x, words: "it is pushed away from the middle, more strongly further out" },
  swing: { name: "a swing", force: (x: number) => -Math.sin(x), words: "x is the angle of a stiff pendulum" },
} as const;
export type LawName = keyof typeof LAWS;
export type State = [x: number, v: number];

const STEP = 0.01;
/** The state after the time t, which may be negative: exactly for three laws, and by small steps for the swing. */
export function later(law: LawName, [x, v]: State, t: number): State {
  if (law === "ball") return [x + v * t - (t * t) / 2, v - t];
  if (law === "spring") return [x * Math.cos(t) + v * Math.sin(t), v * Math.cos(t) - x * Math.sin(t)];
  if (law === "hill") return [x * Math.cosh(t) + v * Math.sinh(t), v * Math.cosh(t) + x * Math.sinh(t)];
  const n = Math.ceil(Math.abs(t) / STEP);
  const h = n ? t / n : 0;
  const f = LAWS[law].force;
  for (let i = 0; i < n; i++) {
    const [a1, b1] = [v, f(x)];
    const [a2, b2] = [v + (h / 2) * b1, f(x + (h / 2) * a1)];
    const [a3, b3] = [v + (h / 2) * b2, f(x + (h / 2) * a2)];
    const [a4, b4] = [v + h * b3, f(x + h * a3)];
    [x, v] = [x + (h / 6) * (a1 + 2 * a2 + 2 * a3 + a4), v + (h / 6) * (b1 + 2 * b2 + 2 * b3 + b4)];
  }
  return [x, v];
}

/** A spring whose full turn takes the time 1. How many of its motions are at x1 at the time 0 and at x2 after `gap` turns? For one motion its velocity divided by ω. */
export function between(x1: number, x2: number, gap: number): { kind: "one"; q: number } | { kind: "none" } | { kind: "all" } {
  const half = gap * 2;
  if (Math.abs(half - Math.round(half)) < 1e-9) return Math.abs(x2 - (Math.round(half) % 2 ? -x1 : x1)) < 1e-9 ? { kind: "all" } : { kind: "none" };
  const angle = 2 * Math.PI * gap;
  return { kind: "one", q: (x2 - x1 * Math.cos(angle)) / Math.sin(angle) };
}
