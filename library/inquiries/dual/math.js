// The mathematics of the pieces, without a page.
const range = (n, from = 0) => Array.from({ length: n }, (_, i) => i + from);
const sum = (l) => l.reduce((a, b) => a + b, 0);

// ---- board: six by six, bars of four
export const N = 6;
export const bars = range(N).flatMap((r) => range(N - 3).flatMap((c) => [range(4).map((i) => r * N + c + i), range(4).map((i) => (c + i) * N + r)]));
export const weighing = (w) => ({ bad: bars.filter((b) => sum(b.map((i) => w[i])) !== 0), all: sum(w) });
export const goodWeights = range(N * N).map((i) => [0, 1, 0, -1][(Math.floor(i / N) + (i % N)) % 4]);

// ---- signed: the figure of eight cells, [row, column], and its dominoes
export const figure = [[0, 0], [0, 1], [0, 2], [1, 1], [2, 1], [3, 0], [3, 1], [3, 2]];
export const dominoes = [[0, 1], [1, 2], [1, 3], [3, 4], [4, 6], [5, 6], [6, 7]];
export const covered = (n) => figure.map((_, c) => sum(dominoes.map((d, i) => (d.includes(c) ? n[i] : 0))));

// ---- soldiers: a board with 11 columns, 4 rows of desert and 5 rows below the line. Row 0 is the highest.
export const W = 11, H = 9, DESERT = 4;
export const army = () => range(W * H).map((i) => Math.floor(i / W) >= DESERT);
export const jumps = (a, i) => {
  if (!a[i]) return [];
  const r = Math.floor(i / W), c = i % W;
  return [[-1, 0], [1, 0], [0, -1], [0, 1]].filter(([x, y]) => r + 2 * x >= 0 && r + 2 * x < H && c + 2 * y >= 0 && c + 2 * y < W && a[i + x * W + y] && !a[i + 2 * (x * W + y)]).map(([x, y]) => i + 2 * (x * W + y));
};
export const jump = (a, i, j) => a.map((v, k) => (k === i || k === (i + j) / 2 ? false : k === j ? true : v));
/** The highest row of the desert with a soldier in it, 0 if there is none. */
export const reach = (a) => { const i = a.indexOf(true); return i < 0 ? 0 : Math.max(0, DESERT - Math.floor(i / W)); };
export const sigma = (Math.sqrt(5) - 1) / 2;
/** The weight of the soldiers, seen from the cell in the fifth row over the middle column. */
export const heavy = (a) => sum(a.map((v, i) => (v ? sigma ** (1 + Math.floor(i / W) + Math.abs((i % W) - 5)) : 0)));

// ---- stripes: a measurement is given by the point p of its line 1 that is nearest to the origin
export const covector = ([x, y]) => { const n = x * x + y * y; return [x / n, y / n]; };
export const value = ([a, b], [x, y]) => a * x + b * y;

// ---- plate: averages of x, y, x², xy, y² over three points and over the disc
export const plateNames = ["x", "y", "x^2", "xy", "y^2"];
export const disc = [0, 0, 0.25, 0, 0.25];
export const averages = (P) => [([x]) => x, ([, y]) => y, ([x]) => x * x, ([x, y]) => x * y, ([, y]) => y * y].map((f) => sum(P.map(f)) / P.length);

// ---- guests: a seating as a list of table numbers, made the same for all names of the tables
export const seating = (t) => { const seen = []; return t.map((x) => (seen.includes(x) || seen.push(x), seen.indexOf(x))).join(""); };
export const bell = (n) => { let row = [1]; for (let i = 0; i < n; i++) { const next = [row.at(-1)]; for (const x of row) next.push(next.at(-1) + x); row = next; } return row[0]; };

// ---- clones: cells [x, y] as x + 8 y
export const C = 8;
export const clonesStart = [0, 1, C];
export const canSplit = (s, i) => s.includes(i) && i % C < C - 1 && i < C * (C - 1) && !s.includes(i + 1) && !s.includes(i + C);
export const split = (s, i) => [...s.filter((k) => k !== i), i + 1, i + C];
export const cloneWeight = (s) => sum(s.map((i) => 2 ** -((i % C) + Math.floor(i / C))));
