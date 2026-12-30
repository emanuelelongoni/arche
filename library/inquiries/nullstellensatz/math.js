// The mathematics of the pieces, without a page, and the sentences that they say.
export const range = (n) => [...Array(n).keys()];
const product = (l) => l.reduce((a, b) => a * b, 1);
const words = ["none", "one", "two", "three", "four", "five", "six"];

// The table of nine signs: the boxes 0 to 8, row by row. A wish is a list of boxes and what their product shall be.
export const TABLE = [[0, 1, 2], [3, 4, 5], [6, 7, 8], [0, 3, 6], [1, 4, 7], [2, 5, 8]].map((l, i) => [l, i === 5 ? -1 : 1]);
/** The star: line k goes from tip k to tip k + 2. Two lines cross in each of the ten points. */
export const PAIRS = range(5).flatMap((i) => range(5).filter((j) => j > i).map((j) => [i, j]));
export const STAR = range(5).map((k) => [range(10).filter((p) => PAIRS[p].includes(k)), k === 4 ? -1 : 1]);
/** Where the pieces have a minus at the beginning. */
export const FIRST = { signs: [0, 4, 5], star: [0, 3, 7] };
export const kept = (wishes, signs) => wishes.map(([l, want]) => product(l.map((b) => signs[b])) === want);
export const tell = (wishes, signs) => {
  const n = kept(wishes, signs).filter(Boolean).length, all = words[wishes.length];
  return `You have ${words[n]} of the ${all} wishes.` + (n === wishes.length - 1 ? " One is missing." : "");
};

// Three people and six conditions. A condition is a list of what must not all be true: ["a", 0] means that Ada does not come.
export const PEOPLE = { a: "Ada", b: "Ben", c: "Clara" };
export const RULES = [
  [[["a", 0], ["b", 0]], "neither Ada nor Ben comes"],
  [[["a", 1], ["c", 0]], "Ada comes without Clara"],
  [[["b", 1], ["c", 0]], "Ben comes without Clara"],
  [[["c", 1], ["a", 0]], "Clara comes without Ada"],
  [[["c", 1], ["b", 0]], "Clara comes without Ben"],
  [[["a", 1], ["b", 1]], "Ada and Ben both come"],
];
/** The condition that a branch violates, or -1. The branch is a list of [person, 0 or 1]. */
export const violated = (path) => RULES.findIndex(([l]) => l.every(([p, v]) => path.some(([q, w]) => p === q && v === w)));
/** The product of a branch, as a formula. */
export const term = (path) => path.map(([p, v]) => (v ? p : `(1-${p})`)).join("") || "1";
/** All ends of a tree. A tree is null or { ask, sides: [no, yes] }. */
export const ends = (tree, path = []) => (tree ? tree.sides.flatMap((t, v) => ends(t, [...path, [tree.ask, v]])) : [path]);
export const value = (path, x) => product(path.map(([p, v]) => (v ? x[p] : 1 - x[p])));

// x + y = 1, xy = 1 and x = a: the number that must not be 0
export const left = ([u, v]) => [u * u - v * v - u + 1, 2 * u * v - v];
export const ROOTS = [[0.5, Math.sqrt(3) / 2], [0.5, -Math.sqrt(3) / 2]];
export const near = (a, e = 0.045) => ROOTS.find((r) => Math.hypot(a[0] - r[0], a[1] - r[1]) < e);

// The dominoes: the cuts in the order in which they were made. How deep does each step lie?
export function depths(cuts, n = 16) {
  let parts = [[0, n, 0]];
  for (const c of cuts) parts = parts.flatMap((p) => (p[0] < c && c < p[1] ? [[p[0], c, p[2] + 1], [c, p[1], p[2] + 1]] : [p]));
  return parts;
}
export const degree = (cuts, n = 16) => {
  const p = depths(cuts, n);
  return p.every(([a, b]) => b === a + 1) ? 2 + Math.max(...p.map((x) => x[2])) : null;
};

// The rumour: v[s] is one divided by what stands here for s pairs
export const OFFER = [[2, 6, 7, 21], [24, 30, 36, 42], [48, 60, 120, 216]];
/** What the partners of the next person add up to, and what it should be, as numbers. */
export const rumour = (v, s) => [s === 3 ? 0 : (6 - 2 * s) / v[s], s ? 1 / v[s - 1] : 1];
export const agrees = (v, s) => Math.abs(rumour(v, s)[0] - rumour(v, s)[1]) < 1e-12;

// Four cards: at each place [which card, 1 if its face is up and -1 if not]. Places: 0 top left, 1 top right, 2 bottom left, 3 bottom right.
export const START = range(4).map((i) => [i, 1]);
const move = (to, flip) => (s) => range(4).map((p) => [s[to[p]][0], s[to[p]][1] * (flip.includes(p) ? -1 : 1)]);
const then_ = (f, g) => (s) => g(f(s));
const rows = move([2, 3, 0, 1], []), columns = move([1, 0, 3, 2], []), right = move([0, 1, 2, 3], [1, 3]), bottom = move([0, 1, 2, 3], [2, 3]);
export const ACTIONS = [rows, columns, then_(rows, columns), right, bottom, then_(right, bottom), then_(rows, right), then_(columns, bottom), then_(then_(rows, right), then_(columns, bottom))];
export const NAMES = ["exchange rows", "exchange columns", "the two to the left", "turn right side", "turn bottom row", "the two to the left", "exchange rows, turn right side", "exchange columns, turn bottom row", "the two to the left"];
export const seen = (s) => {
  const home = s.every(([c], p) => c === p), up = s.filter((c) => c[1] === 1).length;
  if (home && up === 4) return "Every card is as it was at the beginning.";
  if (home && up === 0) return "Every card is at its first place, and all four are turned over.";
  return `${home ? "Every card is at its first place" : "Some cards are at other places"}. ${up === 4 ? "All faces are up." : up === 0 ? "All faces are down." : `${words[4 - up][0].toUpperCase() + words[4 - up].slice(1)} of the four ${up === 3 ? "is" : "are"} turned over.`}`;
};

// x^4 - 4x + 3.2 = (x^2 - t)^2 + rest
export const f = (x) => x ** 4 - 4 * x + 3.2;
export const rest = (t, x) => 2 * t * x * x - 4 * x + 3.2 - t * t;
/** The smallest value of the rest, for t > 0. */
export const lowest = (t) => 3.2 - t * t - 2 / t;
