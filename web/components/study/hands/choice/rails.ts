/** For each town its stations, and for each station whether its lines to the town and to the capital are there. */
export type Rails = [boolean, boolean][][];

export const full = (sizes: readonly number[]): Rails => sizes.map((n) => Array.from({ length: n }, (): [boolean, boolean] => [true, true]));

export const press = (r: Rails, town: number, station: number, line: 0 | 1): Rails =>
  r.map((t, i) => (i !== town ? t : t.map((s, j) => (j !== station ? s : ((line ? [s[0], !s[1]] : [!s[0], s[1]]) as [boolean, boolean])))));

/** The stations of a town that keep both lines. A round trip needs two of them, and without any the town is cut off. */
export const both = (t: Rails[number]) => t.flatMap(([a, b], j) => (a && b ? [j] : []));

export const state = (r: Rails) => ({
  round: r.findIndex((t) => both(t).length > 1),
  cut: r.findIndex((t) => !both(t).length),
  lost: r.findIndex((t) => t.some(([a, b]) => !a && !b)),
});
