// Which numbers t does a map t ↦ (c₁t, c₂t, …) send through gates of given widths, if only the first k gates count?

export const MAPS = [
  { name: "(t, t, t, …)", c: () => 1 },
  { name: "(t, 2t, 3t, …)", c: (n: number) => n },
  { name: "(t, t/2, t/3, …)", c: (n: number) => 1 / n },
];
export const GATES = [
  { name: "1/n", w: (n: number) => 1 / n },
  { name: "1 everywhere", w: () => 1 },
];
/** They pass if |t| is less than this. For k = Infinity it is 0 if only t = 0 passes. */
export function bound(map: number, gate: number, k: number) {
  if (k === 0) return Infinity;
  const at = (n: number) => GATES[gate].w(n) / MAPS[map].c(n);
  // The quotient is 1, 1/n, 1/n² or n. So it is smallest at the first or at the last gate, or tends to 0.
  if (k === Infinity) return at(2) < at(1) ? 0 : at(1);
  return Math.min(at(1), at(k));
}
