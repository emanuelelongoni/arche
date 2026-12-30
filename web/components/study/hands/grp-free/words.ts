/** Words in letters and their inverses. A small letter is the letter, the capital its inverse: "abA" is a·b·a⁻¹. */
export const partner = (c: string) => (c === c.toLowerCase() ? c.toUpperCase() : c.toLowerCase());
export const inverse = (w: string) => [...w].reverse().map(partner).join("");
/** The reduced form, in one pass from left to right. */
export const reduce = (w: string) => {
  let out = "";
  for (const c of w) out = out.endsWith(partner(c)) ? out.slice(0, -1) : out + c;
  return out;
};
/** The places i at which the letters i and i + 1 are partners. */
export const pairs = (w: string) => [...w].flatMap((c, i) => (w[i + 1] === partner(c) ? [i] : []));
export const strike = (w: string, i: number) => w.slice(0, i) + w.slice(i + 2);
/** Every letter x and its inverse taken out of the word. */
export const without = (w: string, x: string) => [...w].filter((c) => c.toLowerCase() !== x).join("");
/** The word that hangs on n nails and falls with every nail. */
export const cord = (letters: string): string => (letters.length === 1 ? letters : cord(letters.slice(0, -1)) + letters.at(-1)! + inverse(cord(letters.slice(0, -1))) + partner(letters.at(-1)!));

const STEP: Record<string, [number, number]> = { a: [1, 0], A: [-1, 0], b: [0, 1], B: [0, -1] };
/** Where the reduced word r stands in the drawing of the tree. Each step is a bit less than half as long as the one before. */
export const spot = (r: string, first = 70, ratio = 0.48): [number, number] => {
  let [x, y, l] = [0, 0, first];
  for (const c of r) [x, y, l] = [x + l * STEP[c][0], y + l * STEP[c][1], l * ratio];
  return [x, y];
};
/** All reduced words with at most n letters. */
export const ball = (n: number): string[] => {
  let edge = [""];
  const all = [""];
  for (let i = 0; i < n; i++) all.push(...(edge = edge.flatMap((r) => [..."aAbB"].filter((c) => !r.endsWith(partner(c))).map((c) => r + c))));
  return all;
};
