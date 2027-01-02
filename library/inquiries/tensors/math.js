// The mathematics of the pieces.

/** Two hidden groups and three tests: what was counted among a thousand people. */
export const groups = [{ n: 500, t: [0.8, 0.6, 0.7] }, { n: 500, t: [0.2, 0.1, 0.2] }];
export const passed = (g, tests) => g.reduce((s, { n, t }) => s + tests.reduce((x, k) => x * t[k], n), 0);
/** The groups that explain the tables of test 0 with test 1 and with test 2, if their chances in test 0 are s and t. */
export function explain(s, t, g = groups) {
  const all = passed(g, []), x = (passed(g, [0]) - t * all) / (s - t), y = all - x;
  const other = (k) => { const A = passed(g, [0, k]), B = passed(g, [k]), p = (A - t * B) / (s - t); return [p / x, (B - p) / y]; };
  const [b, c] = [other(1), other(2)];
  return [{ n: x, t: [s, b[0], c[0]] }, { n: y, t: [t, b[1], c[1]] }];
}

/** The loops of a permutation: to each place the number of its loop. */
export function loops(p) {
  const at = p.map(() => -1);
  let n = 0;
  for (let i = 0; i < p.length; i++) if (at[i] < 0) { for (let k = i; at[k] < 0; k = p[k]) at[k] = n; n++; }
  return { at, n };
}

const ring = (r, n, k0 = 0) => Array.from({ length: n }, (_, k) => [300 + r * Math.sin((2 * Math.PI * (k + k0)) / n), 260 - r * Math.cos((2 * Math.PI * (k + k0)) / n)]);
const turn = (n, a = 0) => Array.from({ length: n }, (_, i) => [a + i, a + ((i + 1) % n)]);
export const nets = {
  prism: { at: [...ring(235, 3), ...ring(90, 3)], lines: [...turn(3), ...turn(3, 3), [0, 3], [1, 4], [2, 5]] },
  cube: { at: [...ring(235, 4, 0.5), ...ring(95, 4, 0.5)], lines: [...turn(4), ...turn(4, 4), [0, 4], [1, 5], [2, 6], [3, 7]] },
  houses: { at: ring(225, 6), lines: [...turn(6), [0, 3], [1, 4], [2, 5]] },
  tetra: { at: [...ring(235, 3), [300, 260]], lines: [...turn(3), [0, 3], [1, 3], [2, 3]] },
};
/** The lines at each corner, against the clock as one sees it (y runs down). */
export const around = ({ at, lines }) => at.map(([x, y], i) => lines.map(([a, b], k) => [a === i ? b : b === i ? a : -1, k]).filter(([j]) => j >= 0).map(([j, k]) => [Math.atan2(y - at[j][1], at[j][0] - x), k]).sort((u, v) => u[0] - v[0]).map((u) => u[1]));
/** 1 for the colours 1, 2, 3 against the clock, -1 for with the clock, 0 if two are equal or one is missing. */
export const sign = ([a, b, c]) => (a && b && c && a !== b && b !== c && a !== c ? ((b - a + 3) % 3 === 1 ? 1 : -1) : 0);

/** The first rows of Pascal's triangle, modulo p. */
export function pascal(rows, p) {
  const t = [[1]];
  while (t.length < rows) { const a = t.at(-1); t.push([1, ...a.slice(1).map((x, i) => (x + a[i]) % p), 1]); }
  return t;
}

/** Can the words v and w be mistaken for each other, with n letters in a ring? */
export const near = (n, v, w) => v.every((a, i) => [0, 1, n - 1].includes((a - w[i] + n) % n));

/** A rib of the umbrella that is opened by the angle a (in degrees) from the handle. */
export const rib = (a, k) => { const r = Math.PI / 180; return [Math.sin(a * r) * Math.cos(72 * k * r), Math.sin(a * r) * Math.sin(72 * k * r), Math.cos(a * r)]; };
export const dot = (u, v) => u.reduce((s, x, i) => s + x * v[i], 0);
