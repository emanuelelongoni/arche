/** The corners 0 … 7 of a cube, joined if they differ in one binary digit; a tree with seven edges, and the five letters. */
export const joined = (p: number) => [p ^ 1, p ^ 2, p ^ 4];
/** Bottom: 0 1 3 2, top: 4 5 7 6. The tree has the four upright edges and three edges of the bottom. */
export const LETTERS: [number, number][] = [
  [2, 0],
  [4, 5],
  [5, 7],
  [7, 6],
  [6, 4],
];
/** The letter ±1 … ±5 of a step, or 0 on the tree. */
export const letter = (p: number, q: number) => {
  const k = LETTERS.findIndex(([a, b]) => (a === p && b === q) || (a === q && b === p));
  return k < 0 ? 0 : LETTERS[k][0] === p ? k + 1 : -(k + 1);
};
/** The thread pulled tight: steps back are taken out. */
export const tight = (walk: number[]) => walk.reduce<number[]>((t, p) => (t.length > 1 && t[t.length - 2] === p ? t.slice(0, -1) : [...t, p]), []);
export const word = (walk: number[]) => tight(walk).slice(1).map((q, i) => letter(tight(walk)[i], q)).filter((l) => l !== 0);
