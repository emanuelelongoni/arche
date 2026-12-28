// The calculations behind the pieces, apart from drawing, so that check.mjs can test them.

/** One step of the game: each number becomes its distance from the number before it. */
export const step = (a) => a.map((v, i) => Math.abs(v - a[(i + a.length - 1) % a.length]));
export const many = (n, one, more) => `$${n}$ ${n === 1 ? one : more}`;
export function circleSays(a, steps) {
  const odd = a.filter((v) => v % 2).length, start = steps ? `After ${many(steps, "step", "steps")}` : "At the start";
  if (a.every((v) => v === 0)) return `${start}: nothing is left.`;
  return `${start}: ${odd ? `${many(odd, "number is", "numbers are")} odd` : "all numbers are even"}, and the largest is $${Math.max(...a)}$.`;
}

/** What multiplying by a does on the clock with m hours. */
export const timesTable = (m, a) => Array.from({ length: m }, (_, r) => (a * r) % m);
export function clockSays(m, a) {
  const out = timesTable(m, a), w = new Set(out).size, f = out.filter((v) => v === 0).length;
  return `Multiplying by $${a}$ sends ${many(f, "hour", "hours")} to $0$ and reaches ${many(w, "hour", "hours")}. $${f} \\cdot ${w} = ${m}$. ${f === 1 ? "It forgets nothing." : "It forgets."}`;
}

/** Rows of noughts and ones without end. A rule is a list of exponents that begins with 0. */
export const RULES = [[[0, 1], "$1 + x$"], [[0, 2], "$1 + x^2$"], [[0, 1, 2], "$1 + x + x^2$"], [[0, 1, 3], "$1 + x + x^3$"]];
/** The past of a row, from `lo` to `hi`: `free` are its values at the places 0 to d−1. */
export function past(rule, row, free, lo, hi) {
  const d = Math.max(...rule), b = new Map(free.map((v, i) => [i, v])), at = (k) => row.get(k) ?? 0;
  for (let k = d; k <= hi; k++) b.set(k, rule.slice(1).reduce((s, e) => s ^ b.get(k - e), at(k)));
  for (let k = -1; k >= lo; k--) b.set(k, rule.slice(0, -1).reduce((s, e) => s ^ b.get(k + d - e), at(k + d)));
  return b;
}
/** Does this past stop on both sides? Far from the ones of the row, d noughts side by side decide it. */
export function short(rule, row, free) {
  const d = Math.max(...rule), on = [...row].filter(([, v]) => v).map(([k]) => k);
  const lo = Math.min(0, ...on) - 2 * d - 1, hi = Math.max(0, ...on) + 2 * d + 1, b = past(rule, row, free, lo, hi);
  return Array.from({ length: d }, (_, i) => b.get(lo + i) || b.get(hi - i)).every((v) => !v);
}
export function pastSays(rule, row, free) {
  const some = [...row.values()].some(Boolean), all = `The row below has $${2 ** Math.max(...rule)}$ pasts.`;
  if (!short(rule, row, free)) return `${all} This one has ones without end.`;
  if (!some) return `${all} This one has no ones at all.`;
  const n = [...past(rule, row, free, -60, 60).values()].filter(Boolean).length;
  return `${all} This one is short: it has only ${many(n, "one", "ones")}.`;
}

/** Tables of differences. */
export const cubic = (c, n) => Array.from({ length: n }, (_, k) => c[0] + c[1] * k + (c[2] * k * (k - 1)) / 2 + (c[3] * k * (k - 1) * (k - 2)) / 6);
export const differences = (row, times) => {
  const rows = [row];
  for (let i = 0; i < times; i++) rows.push(rows[i].slice(1).map((v, k) => v - rows[i][k]));
  return rows;
};
export const TABLES = [
  { c: [2, 3, 4, 1], at: 4, by: 3 },
  { c: [5, -1, 2, 2], at: 6, by: -2 },
  { c: [0, 7, -3, 1], at: 3, by: 1 },
  { c: [1, 0, 6, -1], at: 5, by: -5 },
  { c: [9, 4, 1, 3], at: 7, by: 10 },
];

/** Sums of words in D and x: a map from word to whole number. */
export const rewrite = (sum, word, i) => {
  const out = new Map(sum), n = out.get(word);
  out.delete(word);
  for (const w of [`${word.slice(0, i)}xD${word.slice(i + 2)}`, word.slice(0, i) + word.slice(i + 2)]) out.set(w, (out.get(w) ?? 0) + n);
  return new Map([...out].sort(([v], [w]) => w.length - v.length || (v < w ? 1 : -1)));
};
export const places = (word) => [...word].flatMap((_, i) => (word.slice(i, i + 2) === "Dx" ? [i] : []));
export const isSorted = (sum) => [...sum.keys()].every((w) => !places(w).length);

/** Products of triples: the tables of multiplying by two triples u and w. For one t the box is flat. */
export const PRODUCTS = [
  { u: [[1, 0, 0], [0, 1, 0], [0, 0, 1]], w: [[0, 0, 1], [1, 0, 0], [0, 1, 0]], flat: -1 },
  { u: [[1, 0, 0], [0, 1, 0], [0, 0, 1]], w: [[0, -1, 0], [1, 0, 0], [0, 0, 2]], flat: -0.5 },
  { u: [[1, 0, 1], [0, 1, 2], [0, -1, 0]], w: [[-1, 2, -1], [-1, -1, 1], [-2, 0, -1]], flat: -0.4 },
];
export const plus = (P, t) => P.u.map((r, i) => r.map((v, j) => v + t * P.w[i][j]));
export const det = ([a, b, c]) => a[0] * (b[1] * c[2] - b[2] * c[1]) - a[1] * (b[0] * c[2] - b[2] * c[0]) + a[2] * (b[0] * c[1] - b[1] * c[0]);
/** The eight corners of the box, seen from a side on which it becomes a line when it is flat. */
export function corners(P, t) {
  const col = (M, j) => M.map((r) => r[j]), add = (a, b, s = 1) => a.map((v, i) => v + s * b[i]), dot = (a, b) => a.reduce((s, v, i) => s + v * b[i], 0);
  const unit = (a) => a.map((v) => v / Math.hypot(...a)), cross = (a, b) => [a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0]];
  const F = plus(P, P.flat), eye = unit(add(col(F, 0), col(F, 1), 0.6)), x = unit(cross(eye, Math.abs(eye[2]) < 0.8 ? [0, 0, 1] : [1, 0, 0])), y = cross(eye, x), M = plus(P, t);
  return Array.from({ length: 8 }, (_, k) => {
    const v = [0, 1, 2].reduce((s, j) => add(s, col(M, j), (k >> j) & 1), [0, 0, 0]);
    return [dot(v, x), dot(v, y)];
  });
}
/** Exact, since t is a multiple of 1/20 and the tables are whole. */
export const volume = (P, t) => Math.round(det(plus(P, t)) * 8000) / 8000;
export function boxSays(P, t) {
  const v = volume(P, t);
  if (v === 0) return `$t = ${tidy(t)}$. The volume is $0$. The box is flat, and some $v \\neq 0$ goes to $0$.`;
  return `$t = ${tidy(t)}$. The volume is ${v < 0 ? "negative" : "positive"}, so the box is not flat.`;
}
export const tidy = (t) => String(Math.round(t * 100) / 100);
