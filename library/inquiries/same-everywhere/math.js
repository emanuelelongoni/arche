// The mathematics of the pieces, without a page.
export const range = (n) => Array.from({ length: n }, (_, i) => i);
export const orders = (n) => (n === 0 ? [[]] : orders(n - 1).flatMap((p) => range(n).map((i) => [...p.slice(0, i), n - 1, ...p.slice(i)])));

// gates: [i, j] with i < j sends the smaller number to the wire i
export const run = (gates, list) => {
  const x = [...list], steps = [[...x]];
  for (const [i, j] of gates) {
    if (x[i] > x[j]) [x[i], x[j]] = [x[j], x[i]];
    steps.push([...x]);
  }
  return steps;
};
export const sorted = (x) => x.every((a, i) => !i || x[i - 1] <= a);
export const bits = (n) => range(2 ** n).map((s) => range(n).map((i) => (s >> i) & 1));
export const wrong = (n, gates) => bits(n).filter((l) => !sorted(run(gates, l).at(-1)));

// boxes with rules for lists
export const boxes = {
  one: { name: "First box", f: (l) => [...l].reverse().slice(0, -1) },
  two: { name: "Second box", f: (l) => l.filter((x, i) => !i || x !== l[i - 1]) },
  three: { name: "Third box", f: (l) => [...l].sort() },
  four: { name: "Fourth box", f: (l) => (l.length % 2 ? [...l.slice(0, (l.length + 1) / 2), ...l.slice((l.length - 1) / 2)] : [...l.slice(l.length / 2), ...l.slice(0, l.length / 2)]) },
};

// middles of a triangle
const minus = (a, b) => [a[0] - b[0], a[1] - b[1]], size = (a) => Math.hypot(...a);
const weigh = (T, w) => { const s = w[0] + w[1] + w[2]; return [0, 1].map((k) => (w[0] * T[0][k] + w[1] * T[1][k] + w[2] * T[2][k]) / s); };
const sides = (T) => [size(minus(T[1], T[2])), size(minus(T[2], T[0])), size(minus(T[0], T[1]))];
export const middles = {
  lines: { name: "Lines to the middles", f: (T) => weigh(T, [1, 1, 1]) },
  around: { name: "Circle through the corners", f: (T) => { const [a, b, c] = sides(T).map((x) => x * x); return weigh(T, [a * (b + c - a), b * (c + a - b), c * (a + b - c)]); } },
  inside: { name: "Circle inside", f: (T) => weigh(T, sides(T)) },
  heights: { name: "Heights", f: (T) => { const o = middles.around.f(T); return [0, 1].map((k) => T[0][k] + T[1][k] + T[2][k] - 2 * o[k]); } },
};
export const slant = ([a, b, c, d], [x, y]) => [a * x + b * y, c * x + d * y];

// averages of two numbers, and changes of scale
export const means = {
  half: { name: "Half of the sum", f: (x, y) => (x + y) / 2 },
  root: { name: "Root of the product", f: (x, y) => Math.sqrt(x * y) },
  third: { name: "One third of the way up", f: (x, y) => Math.min(x, y) + Math.abs(x - y) / 3 },
  large: { name: "The larger one", f: (x, y) => Math.max(x, y) },
};
export const scales = {
  double: { name: "Twice as much", f: (t) => 2 * t },
  shift: { name: "$10$ more", f: (t) => t + 10 },
  bent: { name: "The square", f: (t) => t * t },
};

// orders and rearrangements of 0, 1, 2 under new names; a change of names is a permutation g
export const rename = (g, order) => order.map((x) => g[x]);
export const conjugate = (g, p) => { const q = []; p.forEach((y, x) => (q[g[x]] = g[y])); return q; };

// maps and marked trees
export const recurrent = (f) => range(f.length).filter((x) => { let y = f[x]; for (let k = 0; k < f.length && y !== x; k++) y = f[y]; return y === x; });
export const toTree = (f) => {
  const S = recurrent(f), way = S.map((x) => f[x]);
  return { way, lines: [...range(way.length - 1).map((i) => [way[i], way[i + 1]]), ...range(f.length).filter((x) => !S.includes(x)).map((x) => [x, f[x]])] };
};
/** Back again: from the lines, the head and the tail. */
export const toMap = (n, lines, head, tail) => {
  const next = range(n).map(() => []);
  for (const [a, b] of lines) next[a].push(b), next[b].push(a);
  const from = (s) => { const up = Array(n).fill(-1), todo = [s]; up[s] = s; for (const x of todo) for (const y of next[x]) if (up[y] < 0) (up[y] = x), todo.push(y); return up; };
  const up = from(tail), way = [head];
  while (way.at(-1) !== tail) way.push(up[way.at(-1)]);
  const S = [...way].sort((a, b) => a - b), f = Array(n).fill(-1);
  S.forEach((x, i) => (f[x] = way[i]));
  const todo = [...way];
  for (const x of todo) for (const y of next[x]) if (f[y] < 0) (f[y] = x), todo.push(y);
  return f;
};

// tossing for a leader
export const toss = (on, coin) => {
  const c = on.map((x) => (x ? +coin() : null));
  return { coins: c, on: c.some((x) => x === 1) ? on.map((x, i) => x && c[i] === 1) : on };
};
/** The average number of rounds with n in the race, exactly. */
export const rounds = (n) => {
  const E = [0, 0], choose = (a, b) => range(b).reduce((s, i) => (s * (a - i)) / (i + 1), 1);
  for (let k = 2; k <= n; k++) E[k] = (1 + range(k).slice(1).reduce((s, j) => s + (choose(k, j) * E[j]) / 2 ** k, 0)) / (1 - 2 / 2 ** k);
  return E[n];
};
