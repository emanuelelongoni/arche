/** Three rules that name a natural number for every set of natural numbers. Each names 0 if nothing is missing. The third one doubles with each row, so the numbers are exact integers. */
export type Rule = { name: string; says: string; rows: number; at: (row: number, place: number) => bigint };

export const RULES: Rule[] = [
  { name: "the smallest", says: "It names the smallest number that is missing. If nothing is missing, it names 0.", rows: 1, at: (_, m) => BigInt(m) },
  { name: "first the even ones", says: "It names the smallest even number that is missing, and if there is none, the smallest odd one. If nothing is missing, it names 0.", rows: 2, at: (k, m) => BigInt(2 * m + k) },
  { name: "first the odd ones, then their doubles", says: "Of the numbers that are missing it names one that can be halved least often, and of these the smallest. The number 0 can be halved for ever, so it comes last. If nothing is missing, it names 0.", rows: Infinity, at: (k, m) => 2n ** BigInt(k) * BigInt(2 * m + 1) },
];

/** How far the climb is: so many whole rows, and so many numbers of the next one. Only the third rule has a number, 0, after all rows. */
export type Place = { rows: number; more: number };

/** What the rule names for the set of everything collected so far, and whether it is there already. */
export function named(r: Rule, { rows, more }: Place): { x: bigint; known: boolean } {
  if (rows < r.rows) return { x: r.at(rows, more), known: false };
  return { x: 0n, known: r.rows < Infinity || more > 0 };
}

export const step = ({ rows, more }: Place): Place => ({ rows, more: more + 1 });
/** To the end of an endless row. */
export const leap = ({ rows }: Place): Place => ({ rows: rows + 1, more: 0 });

/** Whether a number has been collected. */
export function has(r: Rule, { rows, more }: Place, x: number): boolean {
  if (r.rows === Infinity && x === 0) return rows === Infinity && more > 0;
  let [k, m] = [0, x];
  if (r.rows === 2) [k, m] = [x % 2, Math.floor(x / 2)];
  if (r.rows === Infinity) {
    while (m % 2 === 0) [k, m] = [k + 1, m / 2];
    m = (m - 1) / 2;
  }
  return k < rows || (k === rows && m < more);
}
