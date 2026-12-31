// The tent and its transform, summed over the grid with the spacing D and over the dual grid.
export const tent = (x: number) => Math.max(0, 1 - Math.abs(x));
export const wave = (y: number) => (Math.abs(y) < 1e-12 ? 1 : (Math.sin(Math.PI * y) / (Math.PI * y)) ** 2);

/** The sum of the tent over all multiples of D. */
export const overGrid = (D: number) => {
  let s = 1;
  for (let k = 1; k * D < 1; k++) s += 2 * tent(k * D);
  return s;
};
