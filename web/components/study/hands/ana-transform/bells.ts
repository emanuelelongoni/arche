// A bell with a place and a width, its transforms, and its values at the whole numbers.

export type Bell = { a: number; w: number };
/** After k transforms, at the point x: exp(-π((x-a)/w)²) for k = 0, by the rules for shifting and squeezing for the others. */
export function after(k: number, { a, w }: Bell, x: number): [number, number] {
  const side = k % 4 < 2 ? a : -a;
  if (k % 2 === 0) return [Math.exp(-Math.PI * ((x - side) / w) ** 2), 0];
  const size = w * Math.exp(-Math.PI * w * w * x * x);
  const turn = -2 * Math.PI * side * x;
  return [size * Math.cos(turn), size * Math.sin(turn)];
}
/** The sum of the values of the bell with the width w at all places x + n. */
export function wound(w: number, x: number) {
  let s = 0;
  for (let n = -40; n <= 40; n++) s += Math.exp(-Math.PI * ((x - Math.round(x) + n) / w) ** 2);
  return s;
}
/** cos 2πt, exactly 0 at the quarters: what is left there of a rounded cosine would drown the later terms. */
function crest(t: number) {
  return Math.abs((t % 0.5) - 0.25) < 1e-9 ? 0 : Math.cos(2 * Math.PI * t);
}
/** The same sum minus the area w, from the transform, for x >= 0. */
export function error(w: number, x: number) {
  let s = 0;
  for (let k = 40; k >= 1; k--) s += 2 * w * Math.exp(-Math.PI * k * k * w * w) * crest(k * x);
  return s;
}
