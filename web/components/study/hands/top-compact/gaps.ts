/** An open stretch, given in hundredths. It may reach beyond 0 or 100, and then it contains the end. */
export type Stretch = [number, number];
/** What some open stretches leave out of [0, 100]: closed stretches, perhaps single points. */
export const gaps = (all: Stretch[]) => {
  let left: Stretch[] = [[0, 100]];
  for (const [a, b] of all)
    left = left.flatMap(([l, r]): Stretch[] => {
      if (b <= l || a >= r) return [[l, r]];
      const rest: Stretch[] = [];
      if (a >= l) rest.push([l, a]);
      if (b <= r) rest.push([b, r]);
      return rest;
    });
  return left;
};
