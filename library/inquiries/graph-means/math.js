// The mathematics behind the pieces, without a page, so that check.mjs can test it.
export const range = (n) => Array.from({ length: n }, (_, i) => i);

/** The cubes: three pairs of colours each; 0 red, 1 blue, 2 green, 3 white. */
export const CUBES = [[[1, 2], [3, 3], [0, 3]], [[1, 2], [0, 3], [0, 0]], [[1, 3], [1, 2], [0, 3]], [[0, 0], [1, 3], [0, 2]]];
/** How many ends of the chosen lines lie at each colour. */
export const ends = (lines) => lines.reduce((d, [a, b]) => (d[a]++, d[b]++, d), [0, 0, 0, 0]);
export const good = (lines) => lines.length === 4 && ends(lines).every((v) => v === 2);
/** One pair [front, back] for each of four good lines, each colour once in front and once behind. */
export function turnThem(lines) {
  const out = Array(4).fill(null);
  for (const s of range(4)) {
    if (out[s]) continue;
    let i = s, [from, to] = lines[s];
    for (;;) {
      out[i] = [from, to];
      const j = lines.findIndex((l, k) => !out[k] && l.includes(to));
      if (j < 0) break;
      from = to; to = lines[j][0] === from ? lines[j][1] : lines[j][0]; i = j;
    }
  }
  return out;
}

/** The library. */
export const NAMES = ["Ada", "Ben", "Cora", "Dora", "Emil", "Finn", "Gina"];
export const MET = ["02", "03", "04", "05", "13", "15", "16", "25", "26", "34", "36", "45", "56"];
export const meetings = (stays) => range(7).flatMap((i) => range(i).map((j) => [j, i])).filter(([j, i]) => stays[j].some(([a, b]) => stays[i].some(([c, d]) => a < d && c < b))).map(([j, i]) => `${j}${i}`);
export const TRUTH = [[[13, 18]], [[6, 9]], [[11, 14]], [[4, 7], [17, 20]], [[16, 20]], [[8, 17]], [[5, 12]]];

/** The tower: a position is a list of pegs, the smallest disc first. The place on the map, in a triangle with the side 1. */
const CORNER = [[0, 0], [0.5, Math.sqrt(3) / 2], [1, 0]];
export function onMap(pos) {
  const n = pos.length, at = [0, 1, 2], full = 2 ** n - 1; let x = 0, y = 0;
  for (let k = n - 1; k >= 0; k--) {
    const c = CORNER[at[pos[k]]], w = 2 ** k / full;
    x += w * c[0]; y += w * c[1];
    const [q, r] = [0, 1, 2].filter((p) => p !== pos[k]);
    [at[q], at[r]] = [at[r], at[q]];
  }
  return [x, y];
}
/** The move between two pegs: at most one is allowed. Returns the new position or null. */
export function move(pos, p, q) {
  const a = pos.indexOf(p), b = pos.indexOf(q);
  if (a < 0 && b < 0) return null;
  const k = a < 0 ? b : b < 0 ? a : Math.min(a, b), out = [...pos];
  out[k] = pos[k] === p ? q : p;
  return out;
}
export const positions = (n) => range(3 ** n).map((v) => range(n).map((k) => Math.floor(v / 3 ** k) % 3));
/** The least number of moves until all discs are on the peg p. */
export function toGo(pos, p) { let goal = p, s = 0; for (let k = pos.length - 1; k >= 0; k--) if (pos[k] !== goal) (s += 2 ** k), (goal = 3 - goal - pos[k]); return s; }

/** Havel and Hakimi: the lines of a graph with these numbers of neighbours, or the step at which it fails. */
export function byGreed(list) {
  let left = list.map((d, i) => [d, i]); const lines = [], steps = [];
  while (left.length) {
    left.sort((a, b) => b[0] - a[0] || a[1] - b[1]);
    steps.push(left.map(([d]) => d));
    const [d, i] = left.shift();
    if (d > left.filter(([e]) => e > 0).length) return { lines: null, steps };
    for (const o of left.slice(0, d)) o[0]--, lines.push([i, o[1]]);
  }
  return { lines, steps };
}

/** Graphs as lists of lines; the same up to names? (only for few points) */
export const permutations = (n) => (n === 0 ? [[]] : permutations(n - 1).flatMap((p) => range(n).map((i) => [...p.slice(0, i), n - 1, ...p.slice(i)])));
const key = (a, b) => (a < b ? `${a}${b}` : `${b}${a}`);
const memo = new Map();
export function canon(n, lines) {
  const id = `${n}|${lines.map(([a, b]) => key(a, b)).sort().join()}`;
  if (!memo.has(id)) memo.set(id, permutations(n).map((p) => lines.map(([a, b]) => key(p[a], p[b])).sort().join()).sort()[0]);
  return memo.get(id);
}
export const card = (lines, v) => lines.filter((l) => !l.includes(v)).map((l) => l.map((a) => (a > v ? a - 1 : a)));
export const deck = (n, lines) => range(n).map((v) => canon(n - 1, card(lines, v))).sort();
export const HIDDEN = [[[0, 1], [1, 2], [2, 0], [2, 3], [3, 4]], [[0, 1], [1, 2], [2, 3], [3, 4], [4, 0], [1, 4]], [[0, 1], [0, 2], [0, 3], [1, 2], [3, 4]], [[0, 1], [1, 2], [2, 3], [3, 0], [0, 2], [4, 0], [4, 1]]];

/** The points talk: names after k rounds, as small numbers that are the same in all graphs of the list. */
export function talk(graphs, k) {
  let names = graphs.map(({ n }) => Array(n).fill(0));
  for (let r = 0; r < k; r++) {
    const said = graphs.map(({ n, lines }, g) => range(n).map((v) => `${names[g][v]}:${lines.filter((l) => l.includes(v)).map(([a, b]) => names[g][a === v ? b : a]).sort((x, y) => x - y).join()}`));
    const all = [...new Set(said.flat())].sort();
    names = said.map((s) => s.map((w) => all.indexOf(w)));
  }
  return names;
}
const ring = (v) => v.map((a, i) => [a, v[(i + 1) % v.length]]);
export const PAIRS = {
  trees: [{ n: 7, lines: [[0, 1], [1, 2], [2, 3], [3, 4], [4, 5], [2, 6]] }, { n: 7, lines: [[0, 1], [1, 2], [2, 3], [3, 4], [4, 5], [1, 6]] }],
  rings: [{ n: 6, lines: ring([0, 1, 2, 3, 4, 5]) }, { n: 6, lines: [...ring([0, 2, 4]), ...ring([1, 3, 5])] }],
  paths: [{ n: 6, lines: [[0, 1], [1, 2], [2, 3], [3, 4], [2, 5], [3, 5]] }, { n: 6, lines: [[0, 1], [1, 2], [2, 3], [3, 4], [1, 5], [3, 5]] }],
  threes: [{ n: 6, lines: [...ring([0, 2, 4]), ...ring([1, 3, 5]), [0, 1], [2, 3], [4, 5]] }, { n: 6, lines: [0, 2, 4].flatMap((a) => [1, 3, 5].map((b) => [a, b])) }],
};
