// A bar of chocolate, given by the lengths of its rows from the top. The piece at the top left is poisoned.
// A bite takes a piece and everything to its right and below it, so the rows never grow longer on the way down.
export type Bar = number[];
export interface Bite {
  row: number;
  col: number;
}
export const full = (rows: number, cols: number): Bar => Array<number>(rows).fill(cols);
export const bite = (bar: Bar, { row, col }: Bite): Bar => bar.map((length, r) => (r < row ? length : Math.min(length, col)));
export const left = (bar: Bar) => bar.reduce((a, b) => a + b, 0);
/** Every bite but the poisoned one. */
export const bites = (bar: Bar): Bite[] => bar.flatMap((length, row) => Array.from({ length }, (_, col) => ({ row, col }))).filter((b) => b.row + b.col > 0);

const known = new Map<string, boolean>();
/** Whether the player whose turn it is can force a win, by going through everything that can still happen. */
export function good(bar: Bar): boolean {
  const key = bar.filter(Boolean).join();
  let answer = known.get(key);
  if (answer === undefined) known.set(key, (answer = bites(bar).some((b) => !good(bite(bar, b)))));
  return answer;
}
export const winning = (bar: Bar) => bites(bar).filter((b) => !good(bite(bar, b)));
/** What the page answers: a bite that wins; if there is none, one after which few answers win, and a small one of these, so that the game goes on. */
export function answer(bar: Bar): Bite | null {
  const [best] = winning(bar);
  if (best) return best;
  const weigh = (b: Bite) => winning(bite(bar, b)).length * 1000 + left(bar) - left(bite(bar, b));
  return bites(bar).sort((a, b) => weigh(a) - weigh(b))[0] ?? null;
}
