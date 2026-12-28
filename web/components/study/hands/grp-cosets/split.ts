// The three ways to split 1, 2, 3, 4 into two pairs.

export const SPLIT: [number, number][][] = [
  [[1, 2], [3, 4]],
  [[1, 3], [2, 4]],
  [[1, 4], [2, 3]],
];
/** Where a permutation, as the list of its values, carries each splitting: the partner of p(1) afterwards is p(partner of 1). */
export const moves = (p: number[]) =>
  SPLIT.map((s) => {
    const image = s.map((q) => q.map((x) => p[x - 1]));
    return SPLIT.findIndex(([[one, two]]) => image.some((q) => q.includes(one) && q.includes(two)));
  });
