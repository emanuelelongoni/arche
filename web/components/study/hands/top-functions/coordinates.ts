/** Pairs of functions on the stretch 0 ≤ t < 2π, as the point of the plane whose coordinates are the two values. */
export const PAIRS: { name: string; at: (t: number) => [number, number] }[] = [
  { name: "cos t and sin t", at: (t) => [Math.cos(t), Math.sin(t)] },
  { name: "cos ½t and sin ½t", at: (t) => [Math.cos(t / 2), Math.sin(t / 2)] },
  { name: "sin t and sin 2t", at: (t) => [Math.sin(t), Math.sin(2 * t)] },
];
export const apart = (pair: number, s: number, t: number): number => {
  const [[a, b], [c, d]] = [PAIRS[pair].at(s), PAIRS[pair].at(t)];
  return Math.hypot(a - c, b - d);
};
