// A run, half a kilometre after the other at a steady pace, perhaps with a rest at one place. Times in seconds, places in kilometres.

export interface Race {
  /** Seconds for each half kilometre. */
  pace: number[];
  /** A rest of so many seconds at the end of so many halves. */
  rest?: { at: number; secs: number };
}
export const long = (r: Race) => r.pace.length / 2;
/** When she arrives at x. A rest at x itself comes after that. */
export function arrive({ pace, rest }: Race, x: number): number {
  const h = x * 2;
  let t = 0;
  for (let i = 0; i < pace.length; i++) t += pace[i] * Math.min(1, Math.max(0, h - i));
  return t + (rest && h > rest.at + 1e-9 ? rest.secs : 0);
}
export const total = (r: Race) => arrive(r, long(r));
export const average = (r: Race) => total(r) / long(r);
/** The kilometre that begins at x. */
export const kilometre = (r: Race, x: number) => arrive(r, x + 1) - arrive(r, x);

export interface Piece {
  x0: number;
  x1: number;
  /** The values that the ends are approached with from inside. */
  v0: number;
  v1: number;
}
/** The function x -> kilometre(x), cut into straight pieces. */
export function pieces(r: Race): Piece[] {
  const n = 2 * (long(r) - 1);
  return Array.from({ length: n }, (_, i) => {
    const [x0, x1] = [i / 2, (i + 1) / 2];
    const [p, q] = [kilometre(r, x0 + 1 / 8), kilometre(r, x0 + 3 / 8)];
    return { x0, x1, v0: p - (q - p) / 2, v1: q + (q - p) / 2 };
  });
}
const same = (a: number, b: number) => Math.abs(a - b) < 1e-7;
/** A place where a kilometre begins that takes exactly v, or null if there is none. */
export function find(r: Race, v: number): number | null {
  for (const { x0, x1, v0, v1 } of pieces(r)) {
    if (same(kilometre(r, x0), v)) return x0;
    if (same(v0, v) && same(v1, v)) return (x0 + x1) / 2;
    if ((v0 - v) * (v1 - v) < 0 && !same(v0, v) && !same(v1, v)) return x0 + ((v - v0) / (v1 - v0)) * (x1 - x0);
  }
  const end = long(r) - 1;
  return same(kilometre(r, end), v) ? end : null;
}
/** The places where the time of the window jumps. It has the value `v` there, and just to the right it comes from `after`. */
export function jumps(r: Race): { x: number; v: number; after: number }[] {
  return pieces(r)
    .map((p) => ({ x: p.x0, v: kilometre(r, p.x0), after: p.v0 }))
    .filter((j) => !same(j.v, j.after));
}
/** "4:48", or "about 4:26.7" where the time does not end with the tenths of a second. */
export const told = (s: number) => (same(s * 10, Math.round(s * 10)) ? "" : "about ") + clock(s);
/** "0.50", or "about 0.64" where the place does not end with the hundredths. A place near a half kilometre gets as many digits as it takes to stay on its side of it. */
export function spot(x: number): string {
  if (same(x * 100, Math.round(x * 100))) return x.toFixed(2);
  let n = 2;
  while (n < 9 && Number.isInteger(2 * Number(x.toFixed(n)))) n++;
  return `about ${x.toFixed(n)}`;
}
/** 4:48, or 5:02.4 where it does not come out in seconds. */
export function clock(s: number): string {
  const t = Math.round(s * 10) / 10;
  const m = Math.floor(t / 60 + 1e-9);
  const rest = t - m * 60;
  const whole = same(rest, Math.round(rest));
  return `${m}:${(whole ? String(Math.round(rest)) : rest.toFixed(1)).padStart(whole ? 2 : 4, "0")}`;
}
