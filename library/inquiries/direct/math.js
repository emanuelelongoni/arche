// The mathematics of the pieces, without a page. A rearrangement is a list p: the disc in the slot i goes to the slot p[i].
export const dice = (seed) => () => {
  seed = (seed + 0x6d2b79f5) | 0;
  let t = Math.imul(seed ^ (seed >>> 15), 1 | seed);
  t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
  return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
};
export const one = (n) => Array.from({ length: n }, (_, i) => i);
/** A ring, written with slots from 1. */
export const ring = (n, ...slots) => one(n).map((i) => (slots.includes(i + 1) ? slots[(slots.indexOf(i + 1) + 1) % slots.length] - 1 : i));
/** First p, then q. */
export const chain = (p, q) => p.map((i) => q[i]);
export const back = (p) => one(p.length).map((i) => p.indexOf(i));
export const rests = (p) => p.every((x, i) => x === i);
export const order = (p) => {
  let n = 1;
  for (let q = p; !rests(q); q = chain(q, p)) n++;
  return n;
};
/** Everything that the buttons make, each button given by what it does on each plate. */
export function reach(buttons) {
  const start = buttons[0].map((p) => one(p.length)), seen = new Map([[String(start), start]]), list = [start];
  for (const s of list) for (const b of buttons) {
    const t = s.map((p, i) => chain(p, b[i]));
    if (!seen.has(String(t))) seen.set(String(t), t), list.push(t);
  }
  return list;
}

/** Two plates with five discs: [left, right] for X and for Y. */
export const wirings = {
  first: [[ring(5, 1, 2, 3), ring(5, 1, 2, 3, 4, 5)], [ring(5, 1, 2, 3, 4, 5), ring(5, 1, 2, 3)]],
  second: [[ring(5, 1, 2, 3), ring(5, 1, 2, 3)], [ring(5, 3, 4, 5), ring(5, 1, 4, 5)]],
  third: [[ring(5, 1, 2, 3), ring(5, 1, 2, 4)], [ring(5, 1, 2, 3, 4, 5), ring(5, 1, 2, 3, 4, 5)]],
};

/** Two plates with four discs. */
export const four = {
  a: [[ring(4, 1, 2, 3, 4), ring(4, 3, 4)], [ring(4, 1, 2), ring(4, 1, 3, 2)]],
  b: [[ring(4, 1, 2, 3, 4), ring(4, 3, 4)], [ring(4, 1, 2), ring(4, 1, 2, 3, 4)]],
  c: [[ring(4, 1, 2, 3, 4), ring(4, 1, 2, 4, 3)], [ring(4, 1, 2), ring(4, 2, 4)]],
};
export const orders = (n) => (n === 0 ? [[]] : one(n).flatMap((i) => orders(n - 1).map((p) => [i, ...p.map((x) => x + (x >= i))])));
export const even = (p) => p.reduce((s, x, i) => s + p.slice(i + 1).filter((y) => y < x).length, 0) % 2 === 0;
/** What p does to the three ways to split four discs into two pairs; the way i puts the disc 0 together with i + 1. */
export const splits = (p) => [1, 2, 3].map((i) => {
  const a = p[0], b = p[i];
  return a === 0 ? b - 1 : b === 0 ? a - 1 : one(4).find((x) => x !== 0 && x !== a && x !== b) - 1;
});
/** Rows and columns in an order that shows the blocks of H, a list of pairs. */
export function sorted(H) {
  const rows = orders(4).sort((p, q) => String(splits(p)).localeCompare(String(splits(q))) || String(p).localeCompare(String(q))), columns = [];
  for (const r of rows) for (const [, t] of H.filter(([s]) => String(s) === String(r))) if (!columns.some((c) => String(c) === String(t))) columns.push(t);
  return [rows, columns];
}

/** Three plates: U spares the first, V spares the second. */
export const spare = { U: [one(5), ring(5, 1, 2, 3), ring(5, 1, 2, 3, 4, 5)], V: [ring(5, 2, 4, 5), one(5), ring(5, 1, 4, 2)] };

/** Three arms, each a direction in space. Quarter turns about the axis k. */
export const quarter = (k) => (v) => {
  const [a, b] = [(k + 1) % 3, (k + 2) % 3], w = [...v];
  w[a] = -v[b] + 0;
  w[b] = v[a];
  return w;
};
export const through = (v) => v.map((x) => -x + 0);
export const hand = ([a, b, c]) => a[0] * (b[1] * c[2] - b[2] * c[1]) - a[1] * (b[0] * c[2] - b[2] * c[0]) + a[2] * (b[0] * c[1] - b[1] * c[0]);

/** Straps on a disc: the feet in their order along the rim, as letters. For each foot the rims of its left and right edge. */
export function rims(feet) {
  const n = feet.length, up = one(2 * n), find = (x) => (up[x] === x ? x : (up[x] = find(up[x]))), join = (x, y) => (up[find(x)] = find(y)), L = (i) => 2 * i, R = (i) => 2 * i + 1;
  feet.forEach((c, i) => {
    join(R(i), L((i + 1) % n));
    const k = feet.lastIndexOf(c);
    if (k > i) join(L(i), R(k)), join(R(i), L(k));
  });
  const names = [];
  const of = up.map((_, x) => (names.includes(find(x)) || names.push(find(x)), names.indexOf(find(x))));
  return { count: names.length, left: one(n).map((i) => of[L(i)]), right: one(n).map((i) => of[R(i)]) };
}
