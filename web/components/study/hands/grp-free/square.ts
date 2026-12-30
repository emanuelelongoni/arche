/** The eight motions of a square: [k, s] sends the corner i to the corner k + s·i, counted modulo 4. Corners run counterclockwise from the lower left. */
export type Motion = readonly [number, 1 | -1];
export const MOTIONS: { name: string; m: Motion }[] = [
  { name: "nothing", m: [0, 1] },
  { name: "quarter turn left", m: [1, 1] },
  { name: "half turn", m: [2, 1] },
  { name: "quarter turn right", m: [3, 1] },
  { name: "left and right change", m: [1, -1] },
  { name: "up and down change", m: [3, -1] },
  { name: "mirror along /", m: [0, -1] },
  { name: "mirror along \\", m: [2, -1] },
];
const mod = (n: number) => ((n % 4) + 4) % 4;
/** First h, then g. */
export const after = (g: Motion, h: Motion): Motion => [mod(g[0] + g[1] * h[0]), (g[1] * h[1]) as 1 | -1];
export const undo = ([k, s]: Motion): Motion => [mod(-s * k), s];
export const same = (g: Motion, h: Motion) => g[0] === h[0] && g[1] === h[1];
/** The value of a word: the last letter is done first. */
export const value = (w: string, a: Motion, b: Motion): Motion => {
  const of: Record<string, Motion> = { a, b, A: undo(a), B: undo(b) };
  return [...w].reduce<Motion>((g, c) => after(g, of[c]), [0, 1]);
};
export const goes = ([k, s]: Motion, i: number) => mod(k + s * i);
