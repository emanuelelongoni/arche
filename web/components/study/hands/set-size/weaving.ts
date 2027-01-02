/** Two numbers in thousandths, 0 to 999, woven into one in millionths: first digit of x, first of y, second of x, … */
export const three = (k: number) => String(k).padStart(3, "0");
export const weave = (x: number, y: number) => {
  const [a, b] = [three(x), three(y)];
  return [0, 1, 2].map((i) => a[i] + b[i]).join("");
};
/** The way back: a number in millionths, unwoven into two numbers in thousandths. */
export const unweave = (t: number): [number, number] => {
  const d = String(t).padStart(6, "0");
  return [+(d[0] + d[2] + d[4]), +(d[1] + d[3] + d[5])];
};
/** The fields of the board that the patch around (x, y) touches, a small square cut off at the edge of the board,, and the hundredths of the segment to which they go. */
export const HALF = 40;
export const fields = (x: number, y: number) => {
  const tens = (v: number) => {
    const [lo, hi] = [Math.max(0, v - HALF), Math.min(1000, v + HALF)];
    const out: { d: number; from: number; to: number }[] = [];
    for (let d = Math.floor(lo / 100); d * 100 < hi; d++) out.push({ d, from: Math.max(lo, d * 100), to: Math.min(hi, d * 100 + 100) });
    return out;
  };
  return tens(x).flatMap((p) => tens(y).map((q) => ({ p, q, at: 10 * p.d + q.d })));
};
/** The country of the two walkers. The line of equal height through (x, y) comes to the lower edge y = LOW at the place `height`. */
export const LOW = 220;
export const bend = (y: number) => 38 * Math.sin((LOW - y) / 34) + 0.1 * (LOW - y);
export const height = (x: number, y: number) => x + bend(y);
