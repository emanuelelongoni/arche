/**
 * The number of people in billions, every ten years from 1700 to 2020, from the series of Our World in Data
 * (HYDE, Gapminder, United Nations), https://ourworldindata.org/grapher/population. The older numbers are estimates.
 */
const PEOPLE = [
  0.595, 0.618, 0.648, 0.671, 0.702, 0.753, 0.788, 0.828, 0.901, 0.942, 0.983,
  1.020, 1.090, 1.162, 1.220, 1.276, 1.298, 1.340, 1.415, 1.521, 1.627, 1.767,
  1.895, 2.072, 2.292, 2.493, 3.015, 3.695, 4.448, 5.328, 6.172, 7.022, 7.887,
];
export const FIRST = 1700;
export const LAST = 2020;

export const people = (year: number) => PEOPLE[(year - FIRST) / 10];

/**
 * What somebody announces who knows the numbers of the years from `from` to `to`: the straight line that fits 1 / x best
 * (least squares, one number every ten years), and the year in which it reaches 0. Null if the line does not fall.
 */
export function announced(from: number, to: number) {
  const at: [number, number][] = [];
  for (let y = from; y <= to; y += 10) at.push([y, 1 / people(y)]);
  if (at.length < 2) return null;
  const year = at.reduce((s, p) => s + p[0], 0) / at.length;
  const mean = at.reduce((s, p) => s + p[1], 0) / at.length;
  const slope = at.reduce((s, p) => s + (p[0] - year) * (p[1] - mean), 0) / at.reduce((s, p) => s + (p[0] - year) ** 2, 0);
  if (!(slope < 0)) return null;
  return { lastDay: year - mean / slope, line: (y: number) => mean + slope * (y - year) };
}
