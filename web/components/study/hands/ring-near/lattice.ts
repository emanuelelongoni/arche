// Which points of the plane are near a point of a ring of numbers a + bw?

export type Ring = { w: [number, number]; text: string };
/** Whole numbers and √−5, or (1 + √−19)/2. */
export const RINGS: Record<string, Ring> = {
  five: { w: [0, Math.sqrt(5)], text: "√−5" },
  nineteen: { w: [0.5, Math.sqrt(19) / 2], text: "θ" },
};
/** The nearest a + bw, and how far away it is. */
export function nearest({ w }: Ring, x: number, y: number) {
  let best = { a: 0, b: 0, far: Infinity };
  const b0 = Math.round(y / w[1]);
  for (let b = b0 - 1; b <= b0 + 1; b++) {
    const a = Math.round(x - b * w[0]);
    const far = Math.hypot(x - a - b * w[0], y - b * w[1]);
    if (far < best.far - 1e-9) best = { a, b, far };
  }
  return best;
}
/** a + bw in plain text. */
export function element(a: number, b: number, w: string) {
  const s = (v: number) => (v < 0 ? "−" : "") + Math.abs(v);
  if (!b) return s(a);
  const t = `${Math.abs(b) === 1 ? "" : Math.abs(b)}${w}`;
  return a ? `${s(a)} ${b < 0 ? "−" : "+"} ${t}` : `${b < 0 ? "−" : ""}${t}`;
}
