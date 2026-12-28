// A machine that makes three copies of a sheet, each half as large, and puts them into three frames. The sheet is the unit square.

export type Vec = [number, number];
/** Where the frames have their lower left corners, in sixteenths of the sheet, from 0 to 8. */
export type Frames = Vec[];
/** The lower left corners of all the small sheets after n rounds, in parts of the sheet. */
export function corners(frames: Frames, n: number): Vec[] {
  let all: Vec[] = [[0, 0]];
  for (let i = 0; i < n; i++) all = frames.flatMap(([a, b]) => all.map(([x, y]): Vec => [a / 16 + x / 2, b / 16 + y / 2]));
  return all;
}
/** The point that a frame leaves alone: with its corner at a it carries x to a + x/2. */
export const still = ([a, b]: Vec): Vec => [a / 8, b / 8];
/** What the three points that the frames leave alone tell of the last picture. */
export function lies(frames: Frames): "point" | "line" | "plane" {
  const [p, q, r] = frames;
  if (p[0] === q[0] && p[1] === q[1] && q[0] === r[0] && q[1] === r[1]) return "point";
  return (q[0] - p[0]) * (r[1] - p[1]) === (q[1] - p[1]) * (r[0] - p[0]) ? "line" : "plane";
}
