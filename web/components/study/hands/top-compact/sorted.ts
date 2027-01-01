/** Questions about a number n, each with the answer yes or no. */
export const QUESTIONS: { name: string; yes: (n: number) => boolean }[] = [
  { name: "Is it even?", yes: (n) => n % 2 === 0 },
  { name: "Is it a multiple of 3?", yes: (n) => n % 3 === 0 },
  { name: "Is it a square?", yes: (n) => Number.isInteger(Math.sqrt(n)) },
  { name: "Is it less than 20?", yes: (n) => n < 20 },
];
/** One row for each list of answers that occurs: the answers, the numbers up to `last`, and whether numbers with these answers go on for ever. */
export type Row = { key: string; ns: number[]; endless: boolean };
export const rows = (asked: number[], last: number): Row[] => {
  const found = new Map<string, Row>();
  // The answers depend on n modulo 6 and on being a square, once n is at least 20. Collect the numbers up to `last`. The numbers from 100 to 1000 show all lists that occur for ever: t² and t² + 6 for t = 12, …, 15 give the eight of them, and t + 6j in place of t repeats each.
  for (let n = 1; n <= Math.max(last, 1000); n++) {
    const key = asked.map((q) => (QUESTIONS[q].yes(n) ? "1" : "0")).join("");
    if (!found.has(key)) found.set(key, { key, ns: [], endless: false });
    const row = found.get(key)!;
    if (n <= last) row.ns.push(n);
    if (n >= 100) row.endless = true;
  }
  return [...found.values()].sort((a, b) => Number(b.endless) - Number(a.endless) || (a.key < b.key ? 1 : -1));
};
