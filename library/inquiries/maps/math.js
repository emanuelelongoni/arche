// A crowd is a list f: person x points at f[x].
export const range = (n) => Array.from({ length: n }, (_, i) => i);
export const after = (f, k) => range(f.length).map((x) => { for (let i = 0; i < k; i++) x = f[x]; return x; });
export const occupied = (f, k) => [...new Set(after(f, k))].sort((a, b) => a - b);
/** The people who stand in rings. */
export const inRings = (f) => occupied(f, f.length);
/** After how many moves the number of occupied places stops falling. */
export const settles = (f) => range(f.length + 1).find((k) => occupied(f, k).length === inRings(f).length);
export const ringOf = (f, x) => { const r = [x]; for (let y = f[x]; y !== x; y = f[y]) { if (r.includes(y)) return null; r.push(y); } return r; };
export const rings = (f) => inRings(f).map((x) => ringOf(f, x)).filter((r) => r[0] === Math.min(...r));

// The book: n + 1 pages with numbers from 1 to n.
export const walk = (f, x = 0) => { const seen = []; while (!seen.includes(x)) seen.push(x), (x = f[x]); return { a: seen.indexOf(x), r: seen.length - seen.indexOf(x), seen }; };
export const meeting = (f) => { let s = f[0], q = f[f[0]], t = 1; while (s !== q) (s = f[s]), (q = f[f[q]]), t++; return { t, at: s }; };
export const books = [
  [4, 7, 9, 1, 11, 3, 9, 5, 2, 12, 6, 8, 10],
  [3, 5, 6, 8, 2, 10, 11, 4, 1, 12, 9, 7, 5],
  [6, 12, 4, 9, 5, 7, 2, 10, 3, 11, 8, 1, 4],
];

// Houses. wish[x] lists the houses of x, the best first.
export const points = (wish, left) => Object.fromEntries(left.map((x) => [x, wish[x].find((h) => left.includes(h))]));
export const swapRing = (wish, left, x) => { const to = points(wish, left), r = [x]; for (let y = to[x]; y !== x; y = to[y]) { if (r.includes(y)) return null; r.push(y); } return r; };
export function trade(wish) {
  let left = range(wish.length);
  const gets = [], order = [];
  while (left.length) {
    const r = left.map((x) => swapRing(wish, left, x)).find(Boolean), to = points(wish, left);
    r.forEach((x) => (gets[x] = to[x]));
    order.push(r);
    left = left.filter((x) => !r.includes(x));
  }
  return { gets, order };
}
export const names = ["Ada", "Ben", "Cleo", "Dina", "Emil", "Finn"];
export const wishes = [
  [2, 1, 3, 0, 4, 5],
  [2, 3, 4, 1, 0, 5],
  [3, 0, 1, 2, 5, 4],
  [0, 4, 2, 3, 1, 5],
  [0, 1, 5, 2, 4, 3],
  [3, 4, 1, 5, 2, 0],
];
/** Ben says that the house h is the one that Ben likes best. */
export const lie = (h) => wishes.map((w, x) => (x === 1 ? [h, ...w.filter((y) => y !== h)] : w));

// Half steps. f is a crowd; g(0) = b is asked for, and what follows is drawn.
export const crowdOf = (lengths) => { const f = []; for (const r of lengths) { const s = f.length; for (let i = 0; i < r; i++) f.push(s + ((i + 1) % r)); } return f; };
/** What follows from g(a) = b, added to the partial map g. */
export function follow(f, g, a, b) {
  const h = [...g], path = [a];
  let x = a, y = b;
  for (;;) {
    if (h[x] !== undefined) return { g: h, path, ok: h[x] === y, at: x };
    h[x] = y;
    path.push(y);
    [x, y] = [y, f[x]];
  }
}
export const isHalf = (f, g) => f.every((y, x) => g[x] !== undefined && g[g[x]] === y);

// Hats.
export const clashes = (f, c) => range(f.length).filter((x) => c[x] === c[f[x]]);
export function dress(f) {
  // everyone points at at most one: send away somebody with at most two neighbours
  const go = (people) => {
    if (!people.length) return {};
    const near = (x) => people.filter((y) => y !== x && (f[y] === x || f[x] === y));
    const x = people.find((p) => near(p).length <= 2), c = go(people.filter((y) => y !== x));
    return { ...c, [x]: [0, 1, 2].find((k) => near(x).every((y) => c[y] !== k)) };
  };
  const c = go(range(f.length));
  return range(f.length).map((x) => c[x]);
}
export const hatCrowds = [
  [1, 2, 0, 0, 3, 3, 1, 6, 2, 8],
  [1, 2, 3, 4, 0, 0, 5, 2, 7, 7],
  [1, 0, 3, 4, 2, 1, 5, 4, 7, 0],
  [1, 2, 3, 0, 0, 4, 1, 6, 2, 8],
];

// Orders for everybody.
const back = (f, x) => { const r = ringOf(f, x); return r ? r.at(-1) : x; };
export const orders = {
  two: ["Go two steps", (f, x) => f[f[x]]],
  back: ["In a ring go one step back, else stay", back],
  alone: ["If nobody points at you, go one step, else stay", (f, x) => (f.includes(x) ? x : f[x])],
  stay: ["Stay", (f, x) => x],
};
export const pictures = {
  rings: { f: [1, 2, 3, 0], g: [1, 0], h: [0, 1, 0, 1] },
  tail: { f: [1, 2, 3, 4, 2], g: [1, 2, 0], h: [1, 2, 0, 1, 2] },
  fold: { f: [1, 2, 2, 1, 3], g: [1, 2, 2], h: [1, 2, 2, 1, 0] },
  coil: { f: [1, 2, 3, 4, 3], g: [1, 0], h: [0, 1, 0, 1, 0] },
};
export const isPicture = ({ f, g, h }) => f.every((y, x) => h[y] === g[h[x]]);
export const differs = (order, { f, g, h }) => range(f.length).filter((x) => h[order(f, x)] !== order(g, h[x]));
