// The shadow of the dust C × C after n steps, on a line with the angle deg.

const lefts = (n: number): number[] => (n ? lefts(n - 1).flatMap((x) => [x / 3, x / 3 + 2 / 3]) : [0]);
/** The left lower corners of the squares. Their side is 3^-n. */
export const corners = (n: number) => lefts(n).flatMap((x) => lefts(n).map((y): [number, number] => [x, y]));
/** The shadow as disjoint intervals of the numbers x cos + y sin, for angles from 0 to 90 degrees. */
export function shadow(n: number, deg: number): [number, number][] {
  const [c, s] = [Math.cos((deg * Math.PI) / 180), Math.sin((deg * Math.PI) / 180)];
  const side = 3 ** -n * (c + s);
  const out: [number, number][] = [];
  for (const a of corners(n).map(([x, y]) => x * c + y * s).sort((p, q) => p - q)) {
    const last = out.at(-1);
    if (last && a <= last[1] + 1e-9) last[1] = Math.max(last[1], a + side);
    else out.push([a, a + side]);
  }
  return out;
}
/** How often the shadow of the dust itself is cut in two, if the light is parallel to no side: the number k with 3^-(k+1) <= slope < 3^-k, and 0 if the slope or its inverse is between 1/3 and 1. */
export function cutsAt(deg: number) {
  const slope = Math.tan((Math.min(deg, 90 - deg) * Math.PI) / 180);
  let k = 0;
  while (slope && slope * 3 ** (k + 1) < 1) k++;
  return k;
}
