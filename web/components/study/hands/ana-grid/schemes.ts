/** Rules on a grid for a shape that moves. A row of values is an array; beyond its ends all values are 0. */
export type Rule = "left" | "right" | "both" | "mean" | "parabola";

/** The numbers with which a rule multiplies the left neighbour, the place itself and the right neighbour. */
export const weights = (rule: Rule, r: number): [number, number, number] =>
  rule === "left"
    ? [r, 1 - r, 0]
    : rule === "right"
      ? [0, 1 + r, -r]
      : rule === "both"
        ? [r / 2, 1, -r / 2]
        : rule === "mean"
          ? [(1 + r) / 2, 0, (1 - r) / 2]
          : [(r + r * r) / 2, 1 - r * r, (r * r - r) / 2];

/** One step for a row that is 0 beyond its ends. */
export const step = (row: number[], [a, b, c]: number[]) => row.map((v, i) => a * (row[i - 1] ?? 0) + b * v + c * (row[i + 1] ?? 0));

/** One step on a ring. */
export const turn = (row: number[], [a, b, c]: number[]) => row.map((v, i) => a * row[(i + row.length - 1) % row.length] + b * v + c * row[(i + 1) % row.length]);

/** How many columns to the left and to the right a rule asks. */
export const reach = (rule: Rule): [number, number] => [rule === "right" ? 0 : 1, rule === "left" ? 0 : 1];

/** The hump: height 1 at 0, width 0.4. */
export const hump = (x: number) => (Math.abs(x) < 0.2 ? Math.cos((Math.PI * x) / 0.4) ** 2 : 0);

/** The hump after the time 1/2 in n steps with k = h = 1/(2n), so that r is the speed. Places i·h for |i| ≤ side. */
export function travel(rule: Rule, r: number, n: number) {
  const h = 0.5 / n;
  const side = Math.ceil(1.6 / h);
  const at = Array.from({ length: 2 * side + 1 }, (_, i) => (i - side) * h);
  let row = at.map(hump);
  const w = weights(rule, r);
  for (let i = 0; i < n; i++) row = step(row, w);
  const wrong = Math.max(...row.map((v, i) => Math.abs(v - hump(at[i] - r / 2))));
  return { at, row, wrong, top: Math.max(...row), most: Math.max(...row.map(Math.abs)) };
}

/** Whether the table hears the place from which the true value comes. */
export const hears = (rule: Rule, r: number) => {
  const [q, p] = reach(rule);
  return r <= q && r >= -p;
};

/** The square of the factor by which one step multiplies a wave whose phase changes by t from column to column. */
export const factor = (rule: Rule, r: number, t: number): [number, number] => {
  const [a, b, c] = weights(rule, r);
  return [b + (a + c) * Math.cos(t), (c - a) * Math.sin(t)];
};
