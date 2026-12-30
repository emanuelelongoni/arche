/** The calculations behind the tools of the readings on nilpotent groups. */

/** The place of number i of n in a circle, beginning at the top and going clockwise. */
export const at = (i: number, n: number, r: number, x: number, y: number): [number, number] => {
  const w = (2 * Math.PI * i) / n - Math.PI / 2;
  return [+(x + r * Math.cos(w)).toFixed(1), +(y + r * Math.sin(w)).toFixed(1)];
};

/** One tick: a lamp is then on exactly if it differed from the next one. */
export const tick = (row: number[]) => row.map((v, i) => v ^ row[(i + 1) % row.length]);
