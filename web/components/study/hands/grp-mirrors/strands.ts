/** Strands that change places. The letter k crosses the strands at the places k and k + 1. */
export function strands(word: number[], n: number) {
  const now = Array.from({ length: n }, (_, i) => i);
  const rows = [[...now]];
  const pairs: string[] = [];
  for (const k of word) {
    pairs.push([now[k - 1], now[k]].sort((a, b) => a - b).join());
    [now[k - 1], now[k]] = [now[k], now[k - 1]];
    rows.push([...now]);
  }
  return { rows, pairs };
}
/** Two strands that cross twice, next to each other: the steps of the two crossings. */
export function pull(pairs: string[]): [number, number] | null {
  let best: [number, number] | null = null;
  pairs.forEach((p, j) => {
    const i = pairs.lastIndexOf(p, j - 1);
    if (j > 0 && i >= 0 && (!best || j - i < best[1] - best[0])) best = [i, j];
  });
  return best;
}
/** Pairs in the wrong order at the end. */
export const wrong = (row: number[]) => row.reduce((s, a, i) => s + row.slice(i + 1).filter((b) => b < a).length, 0);
