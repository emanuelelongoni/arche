export type Law = "even" | "die";

/** One observation: a number from 0 to 1, or a throw of a die. */
export const observe = (law: Law, random = Math.random) => (law === "even" ? random() : 1 + Math.floor(random() * 6));
export const F = (law: Law, t: number) => (law === "even" ? Math.min(1, Math.max(0, t)) : Math.min(6, Math.max(0, Math.floor(t))) / 6);

/** The supremum of the distances between staircase and curve, and its place (`below`: it is only approached, from the left of this place). */
export function farthest(law: Law, all: number[]) {
  const x = [...all].sort((a, b) => a - b);
  const n = x.length;
  let best = { d: 0, at: x[0], below: false };
  const look = (d: number, at: number, below: boolean) => {
    if (d > best.d + 1e-12) best = { d, at, below };
  };
  if (law === "die") for (let k = 1; k <= 6; k++) look(Math.abs(x.filter((v) => v <= k).length / n - k / 6), k, false);
  else
    x.forEach((v, i) => {
      if (x[i - 1] !== v) look(Math.abs(v - i / n), v, true);
      if (x[i + 1] !== v) look(Math.abs((i + 1) / n - v), v, false);
    });
  return best;
}
