// Decisions about sets of places: which class of remainders by 2 and by 3 is large. null is a question still open.

export type Verdict = { two: number | null; three: number | null };
/** The places 1 to 6 whose class (by 6) may still be the large one. */
export const open = ({ two, three }: Verdict) => [1, 2, 3, 4, 5, 6].filter((n) => (two === null || n % 2 === two) && (three === null || n % 3 === three));
/** The limit of the sequence that repeats these six values, or null if it is not decided yet. `by` moves the sequence by some places. */
export function limit(v: Verdict, six: number[], by = 0): number | null {
  const values = [...new Set(open(v).map((n) => six[(n - 1 + by) % 6]))];
  return values.length === 1 ? values[0] : null;
}
