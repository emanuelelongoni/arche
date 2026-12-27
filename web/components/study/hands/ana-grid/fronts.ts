import { weights } from "./schemes.ts";

/** The weights (left, own, right) of the rule with three places that moves a line by r and whose jump has the given spread. */
export const spreadWeights = (r: number, spread: number): [number, number, number] => {
  const s = r * r + spread;
  return [(s + r) / 2, 1 - s, (s - r) / 2];
};

/** The slope of a cell: the smaller difference, or 0 if the signs differ. */
export const slope = (left: number, right: number) => (left * right <= 0 ? 0 : Math.abs(left) < Math.abs(right) ? left : right);

/** A table on the places from −side to +side, which goes on with 1 to the left and with 0 to the right. */
const at = (v: number[], i: number) => (i < 0 ? 1 : (v[i] ?? 0));

export const fixed = (v: number[], [a, b, c]: number[]) => v.map((x, i) => a * at(v, i - 1) + b * x + c * at(v, i + 1));

export const looks = (v: number[], r: number) => {
  const s = (i: number) => slope(at(v, i) - at(v, i - 1), at(v, i + 1) - at(v, i));
  return v.map((x, i) => (1 - r) * x + r * at(v, i - 1) - ((r * (1 - r)) / 2) * (s(i) - s(i - 1)));
};

/** The front after n steps. The places run from −side to side, wide enough that the ends have not been reached by the front. */
export function front(step: (v: number[]) => number[], n: number, side: number) {
  let v = Array.from({ length: 2 * side + 1 }, (_, i): number => (i <= side ? 1 : 0));
  for (let k = 0; k < n; k++) v = step(v);
  return v;
}

export const parabola = (r: number) => weights("parabola", r);
