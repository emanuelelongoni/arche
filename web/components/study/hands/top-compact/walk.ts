/** The walk through the square. A time is p / q, with whole numbers 0 ≤ p ≤ q. */
export type Place = [number, number];
const DEPTH = 40;
/** The first digits of p / q in base three, for whole numbers 0 ≤ p ≤ q with q > 0 and 3q ≤ Number.MAX_SAFE_INTEGER, so that all steps are exact. If p / q ends, the form that uses only 0 and 2 is taken where there is one: 1/3 = 0.0222… and 1 = 0.222… */
export const digits = (p: number, q: number, n = DEPTH): number[] => {
  const out: number[] = [];
  let r = p;
  for (let i = 0; i < n; i++) {
    const d = Math.min(2, Math.floor((3 * r) / q));
    r = 3 * r - d * q;
    // What remains is at most 1: a last digit 1 becomes 0222…
    if (d === 1 && r === 0) {
      out.push(0);
      r = q;
    } else out.push(d);
  }
  return out;
};
/** Deal a list of zeros and ones out to x and y, and read both in base two. */
export const deal = (a: number[]): Place => [0, 1].map((k) => a.filter((_, i) => i % 2 === k).reduce((s, d, i) => s + d * 2 ** (-i - 1), 0)) as Place;
const pad = (head: number[], tail: number) => [...head, ...Array(DEPTH + 20 - head.length).fill(tail)];
/** Where one is at the time p / q. In a gap one walks straight; The same bounds for p and q are assumed as in `digits`. `gap` says whether the time lies in a gap, which is then right if the digit 1 occurs among the first 40 whenever it occurs. For q = 540, as in the tool, 7 digits are enough: after three of them they repeat with period 4. */
export const at = (p: number, q: number): { place: Place; gap: boolean } => {
  const d = digits(p, q);
  const i = d.indexOf(1);
  if (i < 0) return { place: deal(d.map((x) => x / 2)), gap: false };
  const head = d.slice(0, i).map((x) => x / 2);
  const [a, b] = [deal([...pad([...head, 0], 1)]), deal([...pad([...head, 1], 0)])];
  // The part of the gap that is over is what comes after the digit 1.
  let r = p;
  for (let k = 0; k <= i; k++) r = 3 * r - d[k] * q;
  const s = r / q;
  return { place: [a[0] + s * (b[0] - a[0]), a[1] + s * (b[1] - a[1])], gap: true };
};
/** The corners of the walk that uses the first n digits: the times as whole numbers over 3 ** n, with their places. */
export const corners = (n: number): { t: number; place: Place }[] => {
  let heads: number[][] = [[]];
  for (let i = 0; i < n; i++) heads = heads.flatMap((h) => [[...h, 0], [...h, 1]]);
  return heads.flatMap((h) => {
    const t = h.reduce((s, d) => 3 * s + 2 * d, 0);
    return [
      { t, place: deal(pad(h, 0)) },
      { t: t + 1, place: deal(pad(h, 1)) },
    ];
  });
};
