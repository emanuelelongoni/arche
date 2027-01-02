// Figures made of the seven strokes of a clock display, as spaces: which of their points are gates, and which figures are homeomorphic.

/** The strokes a to g between the six corners: 0 1 above, 2 3 in the middle, 4 5 below. */
export const STROKES: [number, number][] = [[0, 1], [1, 3], [3, 5], [4, 5], [2, 4], [0, 2], [2, 3]];
export const DIGITS = ["abcdef", "bc", "abdeg", "abcdg", "bcfg", "acdfg", "acdefg", "abc", "abcdefg", "abcdfg"].map((d) => [..."abcdefg"].map((s) => d.includes(s)));
const CORNERS = [0, 1, 2, 3, 4, 5];

const edges = (on: boolean[]) => STROKES.filter((_, i) => on[i]);
/** The number of pieces of a graph with these corners. */
function pieces(corners: number[], lines: [number, number][]) {
  const at = new Map(corners.map((c) => [c, c]));
  for (const [a, b] of lines) {
    const [from, to] = [at.get(a), at.get(b)];
    for (const c of corners) if (at.get(c) === from) at.set(c, to!);
  }
  return new Set(at.values()).size;
}
export const used = (on: boolean[]) => CORNERS.filter((c) => edges(on).some((e) => e.includes(c)));
export const pieceCount = (on: boolean[]) => pieces(used(on), edges(on));
export const arms = (on: boolean[], c: number) => edges(on).filter((e) => e.includes(c)).length;

/** Is the corner a gate? Without it the strokes that end there still have their other points. */
export function cornerGate(on: boolean[], c: number) {
  let extra = 6;
  const cut = edges(on).map(([a, b]): [number, number] => [a === c ? extra++ : a, b === c ? extra++ : b]);
  return pieces([...new Set(cut.flat())], cut) > 1;
}
/** Are the inner points of the stroke gates? */
export function strokeGate(on: boolean[], i: number) {
  const [a, b] = STROKES[i];
  const cut: [number, number][] = [...edges(on.map((v, j) => v && j !== i)), [a, 6], [7, b]];
  return pieces([...new Set(cut.flat())], cut) > 1;
}

const orders = (all: number[]): number[][] => (all.length ? all.flatMap((x) => orders(all.filter((y) => y !== x)).map((p) => [x, ...p])) : [[]]);
/** Two figures have the same shape exactly if they are the same graph once each corner with two strokes has been smoothed away. */
export function shape(on: boolean[]) {
  let lines = edges(on);
  let circles = 0;
  for (const c of CORNERS) {
    const here = lines.filter((e) => e.includes(c));
    if (here.length === 1 && here[0][0] === here[0][1]) {
      lines = lines.filter((e) => e !== here[0]);
      circles++;
    } else if (here.length === 2 && here.every(([a, b]) => a !== b)) {
      const [p, q] = here.map(([a, b]) => (a === c ? b : a));
      lines = [...lines.filter((e) => !here.includes(e)), [p, q]];
    }
  }
  const left = [...new Set(lines.flat())];
  const names = orders(left).map((p) =>
    lines
      .map((e) => e.map((c) => p.indexOf(c)).sort().join("-"))
      .sort()
      .join(" "),
  );
  return `${circles} | ${names.sort()[0]}`;
}
