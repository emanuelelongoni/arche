// The windows of a house of n by n: a press changes a window and its neighbours. States and plans are lists of 0 and 1.
export const neighbours = (n: number, i: number): number[] => {
  const row = Math.floor(i / n);
  const col = i % n;
  return [i, ...(row > 0 ? [i - n] : []), ...(row < n - 1 ? [i + n] : []), ...(col > 0 ? [i - 1] : []), ...(col < n - 1 ? [i + 1] : [])];
};
export const press = (n: number, state: number[], i: number): number[] => {
  const next = [...state];
  for (const j of neighbours(n, i)) next[j] ^= 1;
  return next;
};
/** Presses that light every window from here, as few as possible; null if there are none. Elimination over the field with two elements. */
export function planFor(n: number, state: number[]): number[] | null {
  const N = n * n;
  // Each row: the windows whose presses reach window i, and what window i still needs.
  const rows = Array.from({ length: N }, (_, i) => {
    let bits = 0n;
    for (const j of neighbours(n, i)) bits |= 1n << BigInt(j);
    return state[i] ? bits : bits | (1n << BigInt(N));
  });
  const pivots: number[] = [];
  let r = 0;
  for (let c = 0; c < N; c++) {
    const bit = 1n << BigInt(c);
    const at = rows.findIndex((row, i) => i >= r && (row & bit) !== 0n);
    if (at < 0) continue;
    [rows[r], rows[at]] = [rows[at], rows[r]];
    for (let i = 0; i < N; i++) if (i !== r && rows[i] & bit) rows[i] ^= rows[r];
    pivots.push(c);
    r++;
  }
  const last = 1n << BigInt(N);
  if (rows.some((row) => row === last)) return null;
  const free = Array.from({ length: N }, (_, c) => c).filter((c) => !pivots.includes(c));
  let best: number[] | null = null;
  // At most four free windows for the sizes used here.
  for (let pick = 0; pick < 1 << free.length; pick++) {
    const plan = Array<number>(N).fill(0);
    free.forEach((c, k) => (plan[c] = (pick >> k) & 1));
    pivots.forEach((c, i) => {
      let v = rows[i] & last ? 1 : 0;
      for (const f of free) if (plan[f] && rows[i] & (1n << BigInt(f))) v ^= 1;
      plan[c] = v;
    });
    if (!best || plan.reduce((a, b) => a + b, 0) < best.reduce((a, b) => a + b, 0)) best = plan;
  }
  return best;
}
