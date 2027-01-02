// What the pieces of "The torn receipt" calculate and say.
const R = (n) => Array.from({ length: n }, (_, i) => i), add = (l) => l.reduce((a, b) => a + b, 0);
const minus = (v) => String(v).replace("-", "−"), many = (n, one, more) => `${n === 0 ? "no" : n} ${n === 1 ? one : more}`;
export { minus };

// receipt: a table as a list of rows
export const edge = (t) => [t.map(add), t[0].map((_, j) => add(t.map((r) => r[j])))];
export const OLD = [[5, 9, 6], [7, 4, 3, 6]];
export const ZERO = R(3).map(() => R(4).map(() => 0));
export function receiptSays(t) {
  const [r, c] = edge(t), bad = r.filter((v, i) => v !== OLD[0][i]).length + c.filter((v, j) => v !== OLD[1][j]).length, n = add(r);
  return `${many(n, "crate", "crates").replace(/^no/, "No").replace("-", "−")} in the table. ${bad ? `${bad} of the 7 sums ${bad === 1 ? "is" : "are"} not right yet.` : "All 7 sums are right."}`;
}

// block: cells x[4i + 2j + k]
export const cell = (i, j, k) => 4 * i + 2 * j + k;
const two = [0, 1];
export const faces = (x) => [
  two.map((i) => two.map((j) => x[cell(i, j, 0)] + x[cell(i, j, 1)])),
  two.map((j) => two.map((k) => x[cell(0, j, k)] + x[cell(1, j, k)])),
  two.map((i) => two.map((k) => x[cell(i, 0, k)] + x[cell(i, 1, k)])),
];
export const WANTED = [[[1, 0], [0, 1]], [[1, 0], [0, 1]], [[0, 1], [1, 0]]];
export const friends = (a) => { const x = Array(8); x[0] = x[3] = x[6] = a; x[1] = x[4] = x[7] = 1 - a; x[2] = 0 - a; x[5] = a - 1; return x; };
export function blockSays(x) {
  const good = faces(x).flat(2).filter((v, i) => v === WANTED.flat(2)[i]).length, neg = x.filter((v) => v < 0).length;
  return `${good} of the 12 sums are right.${neg ? ` ${neg} of the 8 numbers ${neg === 1 ? "is" : "are"} negative.` : ""}`;
}

// gears
export const gcd = (a, b) => (b ? gcd(b, a % b) : a);
export const pairs = (m, n, N) => new Set(R(N + 1).map((k) => `${k % m} ${k % n}`));
export const gearsSay = (m, n, N) => `After ${N} ${N === 1 ? "step" : "steps"} the gears stand at ${N % m} and ${N % n}. So far ${pairs(m, n, N).size} of the ${m * n} pairs have occurred.`;

// rule: three ways to fill a table from its edge
export const RULES = [
  ["Last row and column", (r, c) => r.map((v, i) => c.map((w, j) => (i < 2 ? (j < 2 ? 0 : v) : j < 2 ? w : v - c[0] - c[1])))],
  ["As much as possible from the top left", (r, c) => { const a = [...r], b = [...c]; return a.map((_, i) => b.map((_, j) => { const v = Math.min(a[i], b[j]); a[i] -= v; b[j] -= v; return v; })); }],
  ["Spread evenly", (r, c) => r.map((v) => c.map((w) => v / 3 + w / 3 - add(r) / 9))],
  ["In proportion", (r, c) => r.map((v) => c.map((w) => (v * w) / add(r)))],
];
export const swap = (l) => [l[1], l[0], ...l.slice(2)];
/** A ninth or an eighteenth as a mixed number, for the eye. */
export function show(v) {
  for (const q of [1, 2, 3, 6, 9, 18]) { const p = Math.round(v * q); if (Math.abs(p - v * q) < 1e-9) return q === 1 ? minus(p) : `${minus(p)}/${q}`; }
  return minus(v.toFixed(2));
}
export const ruleSays = (t) => { const neg = t.flat().filter((v) => v < -1e-9).length; return `All sums are right. ${neg ? `${neg} of the numbers ${neg === 1 ? "is" : "are"} negative.` : "No number is negative."}`; };

// nine points
export const NINE = R(9).map((k) => [k % 3, Math.floor(k / 3)]);
export const online = (p, q, r) => (q[0] - p[0]) * (r[1] - p[1]) === (q[1] - p[1]) * (r[0] - p[0]);
export const caught = (lines) => NINE.filter((r) => lines.some(([a, b]) => online(NINE[a], NINE[b], r)));
/** The same line always gets the same name: its first two points of the nine. */
export const name = (a, b) => R(9).filter((k) => online(NINE[a], NINE[b], NINE[k])).slice(0, 2);
export const nineSays = (lines) => `${["No line yet", "One line", "Two lines", "Three lines"][lines.length]}. ${["None", "One", "Two", "Three", "Four", "Five", "Six", "Seven", "Eight", "All nine"][caught(lines).length]} of the nine points ${caught(lines).length === 1 ? "is" : "are"} on a line.`.replace("All nine of the nine points", "All nine points");

// rooms: a link is [p, q], and says p a(n+1) - q a(n) = b(n)
export const LINKS = [[1, 1, "whole"], [0, 1, "fixes the left room"], [1, 0, "fixes the right room"], [0, 0, "cut"]];
/** Free choices and conditions, by the rooms that hang together. */
export function count(kinds) {
  let free = 0, conditions = 0, pins = 0;
  const close = () => { pins ? (conditions += pins - 1) : free++; pins = 0; };
  for (const k of kinds) {
    const [p, q] = LINKS[k];
    if (p && q) continue;
    if (!p && q) { pins++; close(); } else if (p && !q) { close(); pins = 1; } else { close(); conditions++; }
  }
  close();
  return [free, conditions];
}
export const roomsSay = (kinds) => { const [f, c] = count(kinds); return `${many(f, "number", "numbers").replace(/^no/, "No")} can be chosen freely. The given list has to satisfy ${many(c, "condition", "conditions")}.`; };
