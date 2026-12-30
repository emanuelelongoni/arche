export type World = "line" | "circle" | "field";
export type Spot = [number, number];
export const NEAR = 34;

/** The order from left to right, as three letters. */
export const onLine = (x: number[]) => [0, 1, 2].sort((i, j) => x[i] - x[j]).map((i) => "ABC"[i]).join("");
/** Whom one meets after A when one goes round once, for angles in turns. */
export const onCircle = (t: number[]) => {
  const from = (i: number) => (((t[i] - t[0]) % 1) + 1) % 1;
  return from(1) < from(2) ? "ABC" : "ACB";
};
/** Move one number between its neighbours: nobody can overtake. */
export const step = (x: number[], i: number, to: number, lo: number, hi: number, gap: number) => {
  const others = x.filter((_, j) => j !== i);
  const low = Math.max(lo, ...others.filter((v) => v < x[i]).map((v) => v + gap));
  const high = Math.min(hi, ...others.filter((v) => v > x[i]).map((v) => v - gap));
  return x.map((v, j) => (j === i ? Math.min(high, Math.max(low, to)) : v));
};
/** The same on a circle of length 1. */
export const turn = (t: number[], i: number, to: number, gap: number) => {
  const rel = (v: number) => ((((v - t[i]) % 1) + 1.5) % 1) - 0.5; // from the old place, between −1/2 and 1/2
  const ahead = Math.min(...t.map((v, j) => (j === i ? 1 : (((v - t[i]) % 1) + 1) % 1)));
  const behind = Math.min(...t.map((v, j) => (j === i ? 1 : (((t[i] - v) % 1) + 1) % 1)));
  const d = Math.min(ahead - gap, Math.max(gap - behind, rel(to)));
  return t.map((v, j) => (j === i ? (((v + d) % 1) + 1) % 1 : v));
};
