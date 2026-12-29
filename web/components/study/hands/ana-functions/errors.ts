/** The mistakes of a scale with a tent, and a weight that wears off towards 500 grams. */
export type Wear = "slow" | "like" | "fast";
export type Makers = "story" | "bound";

/** The greatest mistake of the year n. */
export const height = (m: Makers, n: number) => (m === "story" ? 100 : 100 / Math.sqrt(n));
/** What the scale shows too much in the year n for the weight x. */
export const tooMuch = (m: Makers, n: number, x: number) => height(m, n) * Math.max(0, 1 - Math.abs(((x - 500) * n) / 100 - 1));
/** The weight in the year n: it begins at 500 + c. */
export const weight = (w: Wear, c: number, n: number) => 500 + c / (w === "slow" ? Math.sqrt(n) : w === "like" ? n : n * n);
/** The mistake for this weight, without the detour of the rounding of the weight. */
export const seen = (m: Makers, w: Wear, c: number, n: number) => {
  const u = (c * (w === "slow" ? Math.sqrt(n) : w === "like" ? 1 : 1 / n)) / 100;
  return height(m, n) * Math.max(0, 1 - Math.abs(u - 1));
};
/** What becomes of the mistake for this weight: always the same, 0 from a year on, or smaller and smaller. */
export function outcome(m: Makers, w: Wear, c: number): { kind: "same"; by: number } | { kind: "exact"; from: number } | { kind: "fades" } {
  if (c <= 0) return { kind: "exact", from: 1 };
  if (w === "slow") return { kind: "exact", from: Math.max(1, Math.ceil((200 / c) ** 2 - 1e-9)) };
  if (w === "like" && c >= 200) return { kind: "exact", from: 1 };
  return w === "like" && m === "story" ? { kind: "same", by: c <= 100 ? c : 200 - c } : { kind: "fades" };
}

/** Four families of mistakes on the interval from 0 to 1, each of which goes to 0 at every point. */
export type Family = "kept" | "tents" | "powers" | "blocks";
export const error = (f: Family, n: number, x: number) =>
  f === "kept" ? x * (1 - x) ** n : f === "tents" ? Math.max(0, 1 - Math.abs(n * x - 1)) : f === "powers" ? x ** n : x > 0 && x <= 1 / n + 1e-12 ? 1 : 0;

/** The first step from which on the mistake at x stays below one tenth. Infinite at the end that the powers lack. */
export function waits(f: Family, x: number) {
  if (f === "blocks") return x > 0 ? Math.floor(1 / x + 1e-9) + 1 : 1;
  if (f === "powers") return x >= 1 ? Infinity : x < 0.1 ? 1 : Math.floor(Math.log(0.1) / Math.log(x) + 1e-9) + 1;
  // The tent has passed x for good as soon as n x is above 1.9.
  if (f === "tents") return x > 0 ? Math.floor(1.9 / x + 1e-9) + 1 : 1;
  let n = 1;
  while (x * (1 - x) ** n >= 0.1) n++;
  return n;
}
