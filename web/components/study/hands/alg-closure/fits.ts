// A table fits[x][y] of who speaks what.
export type Fits = boolean[][];
/** All columns that fit every row in `rows`. */
export const common = (fits: Fits, rows: number[]) => fits[0].map((_, y) => y).filter((y) => rows.every((x) => fits[x][y]));
/** All rows that fit every column in `cols`. */
export const speak = (fits: Fits, cols: number[]) => fits.map((_, x) => x).filter((x) => cols.every((y) => fits[x][y]));

// Operations on {0, 1} with two places, as rows f(0,0), f(0,1), f(1,0), f(1,1).
export type Row = number[];
export const GATES: { name: string; places: number; of: (...v: number[]) => number }[] = [
  { name: "and", places: 2, of: (x, y) => x & y },
  { name: "or", places: 2, of: (x, y) => x | y },
  { name: "not", places: 1, of: (x) => 1 - x },
  { name: "one or three", places: 3, of: (x, y, z) => (x + y + z) % 2 },
];
const lists = <T,>(from: T[], n: number): T[][] => (n ? lists(from, n - 1).flatMap((l) => from.map((x) => [...l, x])) : [[]]);
const apply = (g: number, rows: Row[]) => rows[0].map((_, i) => GATES[g].of(...rows.map((r) => r[i])));

/** Everything with two places that can be built from the gates, with one way to build it. */
export function built(gates: number[]) {
  const all: { row: Row; how: string }[] = [
    { row: [0, 0, 1, 1], how: "x" },
    { row: [0, 1, 0, 1], how: "y" },
  ];
  for (let grown = true; grown; ) {
    grown = false;
    const now = [...all];
    for (const g of gates)
      for (const rows of lists(now, GATES[g].places)) {
        const row = apply(g, rows.map((r) => r.row));
        if (all.some((a) => a.row.join() === row.join())) continue;
        const w = rows.map((r) => r.how);
        const b = w.map((h) => (h.length > 1 && !h.startsWith("g(") ? `(${h})` : h));
        all.push({ row, how: [`${b[0]} ∧ ${b[1]}`, `${b[0]} ∨ ${b[1]}`, `not ${b[0]}`, `g(${w.join(", ")})`][g] });
        grown = true;
      }
  }
  return all;
}

const EVEN = lists([0, 1], 4).filter((r) => r.reduce((a, b) => a + b) % 2 === 0);
/** Five short reasons, each as a set of rows. */
export const REASONS: { rows: Row[]; says: string }[] = [
  { rows: [[0]], says: "If all switches are off, the lamp stays off." },
  { rows: [[1]], says: "If all switches are on, the lamp is on." },
  { rows: [[0, 0], [0, 1], [1, 1]], says: "Turning on a switch never turns off the lamp." },
  { rows: [[0, 1], [1, 0]], says: "If every switch is turned round, the lamp changes too." },
  { rows: EVEN, says: "Rows of four with an even sum lead to a row with an even sum." },
];
const keeps = (rows: Row[], places: number, f: (v: number[]) => number) => lists(rows, places).every((of) => rows.some((r) => r.join() === of[0].map((_, i) => f(of.map((o) => o[i]))).join()));
/** A short reason that all these gates respect and the wish does not, or null. */
export const reason = (gates: number[], wish: Row) => REASONS.find(({ rows }) => gates.every((g) => keeps(rows, GATES[g].places, (v) => GATES[g].of(...v))) && !keeps(rows, 2, ([x, y]) => wish[2 * x + y])) ?? null;

/** The largest number of coffees for y euros, at `each` euros a cup and `extra` for the order; null if one cannot even order nothing. */
export const most = (each: number, extra: number, y: number) => (y < extra ? null : Math.floor((y - extra) / each));

/** Small commutative groups as products of remainder groups. */
export const GROUPS = [[1], [2], [3], [4], [2, 2], [5], [6], [7], [8], [4, 2], [9], [12]];
export const holds = (group: number[], g: number) => group.every((n) => g % n === 0);
