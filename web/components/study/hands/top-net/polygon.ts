// Polygons in a circle of radius 1, given by the angles of their corners, from 0 to 1 for once around.

export const TURN = 2 * Math.PI;
const chord = (part: number) => 2 * Math.sin(Math.PI * part);
/** The arcs between neighbours, as pairs of a beginning and a part of the circle. */
export const arcs = (at: number[]): [number, number][] => {
  const s = [...at].sort((a, b) => a - b);
  return s.map((a, i) => [a, i + 1 < s.length ? s[i + 1] - a : s[0] + 1 - a]);
};
/** The length of the closed polygon: 0 for one corner, there and back for two. */
export const length = (at: number[]) => (at.length < 2 ? 0 : arcs(at).reduce((l, [, d]) => l + chord(d), 0));
/** The least number that is not smaller than any length with these corners and more corners above, that is from 0 to 1/2. */
export const above = (at: number[]) => {
  const ends = [...new Set([...at, 0, 0.5])];
  const inner = arcs(ends).filter(([a, d]) => a >= 0 && a + d <= 0.5).reduce((l, [, d]) => l + TURN * d, 0);
  return inner + arcs(ends).filter(([a, d]) => !(a >= 0 && a + d <= 0.5)).reduce((l, [, d]) => l + chord(d), 0);
};
/** A new corner in the middle of each arc, or only of the arcs above. */
export const halve = (at: number[], only: boolean) => [...at, ...arcs(at).flatMap(([a, d]) => (!only || (a >= 0 && a + d <= 0.5) ? [(a + d / 2) % 1] : []))];
