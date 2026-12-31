// A block at the step n with the height n^high and the length n^long, and in which senses it tends to 0.

export type Place = "stays" | "round" | "away";
export type Block = { high: number; long: number; place: Place };
/** The length as a power of n. A block that goes round lies in [0, 1), so it is never longer than 1. */
const long = (b: Block) => (b.place === "round" ? Math.min(0, b.long) : b.long);
export const area = (b: Block) => b.high + long(b);
export const senses = (b: Block) => ({
  // Going round and laid end to end, the blocks pass over each point for ever, unless their lengths have a finite sum.
  points: b.high < 0 || (b.place === "away" ? true : b.place === "stays" ? b.long < 0 : b.long < -1),
  mean: area(b) < 0,
  measure: b.high < 0 || long(b) < 0,
});
/** The space on which the block lives has finite size. */
export const finite = (b: Block) => b.place === "round" || (b.place === "stays" && b.long <= 0);
/** Above large heights stands little area, for all n at once. */
export const smallCaps = (b: Block) => b.high <= 0 || area(b) < 0;
/** Where the n-th block begins, and its length. */
export function where(b: Block, n: number): [number, number] {
  const l = Math.min(n ** b.long, b.place === "round" ? 1 : Infinity);
  if (b.place === "stays") return [0, l];
  if (b.place === "away") return [n, l];
  let from = 0;
  for (let k = 1; k < n; k++) from = (from + Math.min(1, k ** b.long)) % 1;
  return [from, l];
}
