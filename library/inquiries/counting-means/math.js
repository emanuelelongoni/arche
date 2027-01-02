// The mathematics behind the pieces. Nothing here knows about the page.
export const range = (n) => [...Array(n).keys()];
export const sum = (a) => a.reduce((x, y) => x + y, 0);
export const down = (a) => [...a].sort((x, y) => y - x);
// ---- sums as bars ----
export const join = (a, i, j) => (i !== j && a[i] === a[j] ? down([...a.filter((_, k) => k !== i && k !== j), 2 * a[i]]) : null);
export const halve = (a, i) => (a[i] % 2 ? null : down([...a.filter((_, k) => k !== i), a[i] / 2, a[i] / 2]));
export const different = (a) => new Set(a).size === a.length;
/** All sums for n without order, the largest first. */
export const parts = (n, top = n) => (n === 0 ? [[]] : range(Math.min(n, top)).map((i) => Math.min(n, top) - i).flatMap((k) => parts(n - k, k).map((a) => [k, ...a])));
// ---- taking the same away ---- f[i]: partner on the right of the i-th on the left; left = red then ushers, right = blue then ushers
export function walk(f, red, blue, x) {
  const way = [[x, f[x]]];
  while (f[x] >= blue) (x = f[x] - blue + red), way.push([x, f[x]]);
  return way;
}
export function shuffle(n, chance = Math.random) {
  const a = range(n);
  for (let i = n - 1; i > 0; i--) { const j = Math.floor(chance() * (i + 1)); [a[i], a[j]] = [a[j], a[i]]; }
  return a;
}
// ---- the staircase ---- rows of different length, the longest first
export const slope = (a) => { let s = 1; while (s < a.length && a[s] === a[s - 1] - 1) s++; return s; };
export const lay = (a) => { const r = a.at(-1), b = a.slice(0, -1); return r > slope(a) || r > b.length ? null : b.map((x, i) => x + (i < r ? 1 : 0)); };
export const take = (a) => { const s = slope(a), b = a.map((x, i) => x - (i < s ? 1 : 0)); return s < b.at(-1) ? [...b, s] : null; };
// ---- words ----
export const words = (n, k) => (n === 0 ? (k === 0 ? [[]] : []) : [...(k < n ? words(n - 1, k).map((w) => [0, ...w]) : []), ...(k > 0 ? words(n - 1, k - 1).map((w) => [1, ...w]) : [])]);
export const disorder = (w) => { let ones = 0, d = 0; for (const x of w) x ? ones++ : (d += ones); return d; };
export const coefficients = (n, k) => { const c = Array(k * (n - k) + 1).fill(0); words(n, k).forEach((w) => c[disorder(w)]++); return c; };
// ---- queens ----
export const free = (rows, n = 8) => range(n).filter((r) => rows.every((x, i) => x !== r && Math.abs(x - r) !== rows.length - i));
export function dive(chance = Math.random, n = 8) {
  const rows = [], ways = [];
  while (rows.length < n) { const f = free(rows, n); ways.push(f.length); if (!f.length) return { rows, ways, value: 0 }; rows.push(f[Math.floor(chance() * f.length)]); }
  return { rows, ways, value: ways.reduce((a, b) => a * b, 1) };
}
// ---- fingers ----
export const pass = (c, chance = Math.random) => (chance() < 2 ** -c ? c + 1 : c);
// ---- orders and exchanges of 0, 1, 2 ----
export const six = [[0, 1, 2], [0, 2, 1], [1, 0, 2], [1, 2, 0], [2, 0, 1], [2, 1, 0]];
const find = (a) => six.findIndex((b) => b.join() === a.join());
export const names = { ab: [1, 0, 2], bc: [0, 2, 1], ac: [2, 1, 0], turn: [1, 2, 0] };
/** An order is the list of who stands where, an exchange x -> g[x]. r renames x to r[x]. */
export const order = (r, i) => find(six[i].map((x) => r[x]));
export const exchange = (r, i) => find(range(3).map((x) => r[six[i][r.indexOf(x)]]));
/** Which lines stay lines if one renames by r. */
export const kept = (m, r) => m.map((e, i) => m[order(r, i)] === exchange(r, e));
