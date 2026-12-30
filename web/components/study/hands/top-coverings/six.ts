/** The six substitutions u ↦ ωᵏu and u ↦ ωᵏ/u, their subgroups, and the six points over one w. */
type C = [number, number];
const turn = (k: number, [x, y]: C): C => {
  const [c, s] = [Math.cos((2 * Math.PI * k) / 3), Math.sin((2 * Math.PI * k) / 3)];
  return [c * x - s * y, s * x + c * y];
};
const over = ([x, y]: C): C => [x / (x * x + y * y), -y / (x * x + y * y)];
export const apply = (m: { k: number; flip: boolean }, u: C) => turn(m.k, m.flip ? over(u) : u);
export const MAPS = [0, 1, 2].flatMap((k) => [
  { k, flip: false },
  { k, flip: true },
]);
const start: C = [1.6 * Math.cos(0.35), 1.6 * Math.sin(0.35)];
export const six = (): C[] => MAPS.map((m) => apply(m, start));

export const GROUPS = [
  { name: "only u", maps: [0], field: "u", space: "plane of u", note: "Nothing is glued." },
  { name: "u, 1/u", maps: [0, 1], field: "u + 1/u", space: "plane of z", note: "This subgroup is not normal." },
  { name: "u, ω/u", maps: [0, 3], field: "ωu + 1/(ωu)", space: "plane of z", note: "This subgroup is not normal." },
  { name: "u, ω²/u", maps: [0, 5], field: "ω²u + 1/(ω²u)", space: "plane of z", note: "This subgroup is not normal." },
  { name: "u, ωu, ω²u", maps: [0, 2, 4], field: "u³", space: "plane of v", note: "This subgroup is normal." },
  { name: "all six", maps: [0, 1, 2, 3, 4, 5], field: "w", space: "plane of w", note: "All six points are glued." },
];
const near = (p: C, q: C) => Math.hypot(p[0] - q[0], p[1] - q[1]) < 1e-9;
/** The classes of the six points under a subgroup, as lists of their numbers. */
export const orbits = (i: number) => {
  const points = six();
  const out: number[][] = [];
  points.forEach((p, j) => {
    if (out.some((o) => o.includes(j))) return;
    out.push(GROUPS[i].maps.map((m) => points.findIndex((q) => near(q, apply(MAPS[m], p)))));
  });
  return out;
};
