// One function with several limits, and four families of sets that say "close enough".

/** To the left of 0 it comes to 1/2, to the right it begins at 2 and swings down to 1, and at 0 it has the value 5/4. */
export const f = (t: number) => (t > 0 ? 1 + Math.cos(3 * t) / (1 + t) : t < 0 ? 0.5 - t / 5 : 1.25);
export const FAMILIES = [
  { name: "t → ∞", set: "all t > r", limit: 1, has: (t: number, r: number) => t > r },
  { name: "t → 0 from the right", set: "all t with 0 < t < r", limit: 2, has: (t: number, r: number) => 0 < t && t < r },
  { name: "t → 0", set: "all t ≠ 0 with −r < t < r", limit: null, has: (t: number, r: number) => t !== 0 && Math.abs(t) < r },
  { name: "around 0, with 0", set: "all t with −r < t < r", limit: null, has: (t: number, r: number) => Math.abs(t) < r },
];
/** A place in the set that f sends outside of the interval from lo to hi, without its ends, or null. */
export function outside(which: number, r: number, lo: number, hi: number): number | null {
  const out = (t: number) => f(t) <= lo || f(t) >= hi;
  const steps = 4000;
  // Beyond r + 60 the function is nearer than 1/60 to 1, and it goes on swinging to both sides.
  const [a, b] = which === 0 ? [r, r + 60] : which === 1 ? [0, r] : [-r, r];
  if (which === 3 && out(0)) return 0;
  for (let i = 1; i < steps; i++) {
    const t = a + ((b - a) * i) / steps;
    if (t !== 0 && out(t)) return t;
  }
  return null;
}
