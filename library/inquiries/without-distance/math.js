// What the pieces show, without the drawing.
export const range = (n, from = 0) => Array.from({ length: n }, (_, i) => i + from);

// Chapter 1: a board of squares, as a set of the black ones "x y".
export const SIZE = 7;
export const key = (x, y) => `${x} ${y}`;
const STEPS = { 4: [[1, 0], [-1, 0], [0, 1], [0, -1]], 8: [[1, 0], [-1, 0], [0, 1], [0, -1], [1, 1], [1, -1], [-1, 1], [-1, -1]] };
export const ring4 = new Set([[3, 2], [2, 3], [4, 3], [3, 4]].map(([x, y]) => key(x, y)));
export const ring8 = new Set([2, 3, 4].flatMap((x) => [2, 3, 4].map((y) => [x, y])).filter(([x, y]) => x !== 3 || y !== 3).map(([x, y]) => key(x, y)));
const spread = (from, ok, k) => {
  const got = new Set(from.filter(ok)), todo = [...got];
  while (todo.length) {
    const [x, y] = todo.pop().split(" ").map(Number);
    for (const [a, b] of STEPS[k]) {
      const n = key(x + a, y + b);
      if (ok(n) && !got.has(n)) got.add(n), todo.push(n);
    }
  }
  return got;
};
/** The white squares that get wet if paint is poured in all round the board. */
export const wet = (black, k, n = SIZE) => {
  const on = (c) => { const [x, y] = c.split(" ").map(Number); return x >= -1 && y >= -1 && x <= n && y <= n && !black.has(c); };
  return spread([key(-1, -1)], on, k);
};
export const groups = (cells, k) => {
  const left = new Set(cells);
  let n = 0;
  while (left.size) {
    for (const c of spread([[...left][0]], (c) => left.has(c), k)) left.delete(c);
    n++;
  }
  return n;
};
/** Is there a way from the left to the right on black squares, and one from top to bottom on white ones? */
export const ways = (black, w, h, kb = 8, kw = 4) => {
  const inside = (c) => { const [x, y] = c.split(" ").map(Number); return x >= 0 && y >= 0 && x < w && y < h; };
  const a = spread(range(h).map((y) => key(0, y)), (c) => inside(c) && black.has(c), kb), b = spread(range(w).map((x) => key(x, 0)), (c) => inside(c) && !black.has(c), kw);
  return [range(h).some((y) => a.has(key(w - 1, y))), range(w).some((x) => b.has(key(x, h - 1)))];
};

// Cells of a board: "x y" with 0 <= x <= 2w, both odd: a face, both even: a corner, otherwise an edge.
export const kind = (c) => { const [x, y] = c.split(" ").map(Number); return (x & 1) + (y & 1); }; // 0 corner, 1 edge, 2 face
/** x lies on the rim of y (each cell on its own). */
export const rim = (a, b) => {
  const [x, y] = a.split(" ").map(Number), [u, v] = b.split(" ").map(Number);
  return (x === u || (!(x & 1) && Math.abs(x - u) === 1)) && (y === v || (!(y & 1) && Math.abs(y - v) === 1));
};
export const closure = (faces) => {
  const all = new Set();
  for (const f of faces) { const [x, y] = f.split(" ").map(Number); for (const a of [-1, 0, 1]) for (const b of [-1, 0, 1]) all.add(key(x + a, y + b)); }
  return all;
};
export const board = (w, h) => range(2 * h + 1).flatMap((y) => range(2 * w + 1).map((x) => key(x, y)));
/** Colours of all cells, if the faces are given: the colour `wins` takes each rim of its faces. */
export const owned = (w, h, blackFaces, wins) => {
  const faces = board(w, h).filter((c) => kind(c) === 2), mine = faces.filter((f) => blackFaces.has(f) === (wins === "black")), c = closure(mine);
  return new Set(board(w, h).filter((x) => c.has(x) === (wins === "black")));
};
/** In how many pieces does a set of cells fall, by steps between a cell and one on whose rim it lies? */
export const pieces = (cells) => {
  const left = new Set(cells);
  let n = 0;
  while (left.size) {
    const todo = [[...left][0]];
    left.delete(todo[0]);
    while (todo.length) {
      const [x, y] = todo.pop().split(" ").map(Number);
      for (const a of [-1, 0, 1]) for (const b of [-1, 0, 1]) {
        const c = key(x + a, y + b), me = key(x, y);
        if (left.has(c) && (rim(c, me) || rim(me, c))) left.delete(c), todo.push(c);
      }
    }
    n++;
  }
  return n;
};

// Chapter 3: idle cells, in any finite space given by its cells and the relation le(x, y).
export const idle = (cells, le, x) => {
  const around = cells.filter((z) => z !== x && le(x, z)), under = cells.filter((z) => z !== x && le(z, x));
  return around.find((y) => around.every((z) => le(y, z))) ?? under.find((y) => under.every((z) => le(z, y))) ?? null;
};
export const strip = (cells, le, pick = (list) => list[0]) => {
  let now = [...cells];
  for (;;) {
    const out = now.filter((x) => idle(now, le, x) !== null);
    if (!out.length) return now;
    const x = pick(out);
    now = now.filter((c) => c !== x);
  }
};
const face = (x, y) => key(2 * x + 1, 2 * y + 1);
export const shapes = {
  square: [face(0, 0)],
  row: [face(0, 0), face(1, 0), face(2, 0)],
  ring: [0, 1, 2].flatMap((x) => [0, 1, 2].map((y) => [x, y])).filter(([x, y]) => x !== 1 || y !== 1).map(([x, y]) => face(x, y)),
};

// Chapter 4: towns as lists of neighbours, without the place itself.
const grid = (n, k) => range(n * n).map((i) => STEPS[k].map(([a, b]) => [(i % n) + a, Math.floor(i / n) + b]).filter(([x, y]) => x >= 0 && y >= 0 && x < n && y < n).map(([x, y]) => y * n + x));
const petersen = () => {
  const e = range(5).flatMap((i) => [[i, (i + 1) % 5], [i, i + 5], [i + 5, ((i + 2) % 5) + 5]]);
  return range(10).map((v) => e.filter((p) => p.includes(v)).map(([a, b]) => (a === v ? b : a)));
};
export const towns = { king: grid(5, 8), streets: grid(4, 4), star: petersen() };
/** After how many moves of the guard is the thief caught, if both play well? [guard][thief], with the guard to move; Infinity: never. */
export const chase = (net) => {
  const n = net.length, close = net.map((l, i) => [i, ...l]);
  const T = range(n).map((g) => range(n).map((t) => (g === t ? 0 : Infinity)));
  for (let k = 1; ; k++) {
    let some = false;
    for (let g = 0; g < n; g++) for (let t = 0; t < n; t++) {
      if (T[g][t] < Infinity) continue;
      if (close[g].some((w) => w === t || close[t].every((u) => T[w][u] < k))) (T[g][t] = k), (some = true);
    }
    if (!some) return T;
  }
};
/** Where the thief goes when the guard has come to w: as late a capture as possible, and then as many ways out as possible. */
export const flee = (net, T, w, t) => [t, ...net[t]].filter((u) => u !== w || net[t].length === 0).sort((a, b) => (T[w][b] === T[w][a] ? 0 : T[w][b] > T[w][a] ? 1 : -1) || net[b].length - net[a].length)[0];
export const cornered = (net, left, v) => left.find((w) => w !== v && [v, ...net[v]].filter((u) => left.includes(u)).every((u) => u === w || net[w].includes(u))) ?? null;
export const stripTown = (net) => {
  let left = range(net.length);
  for (;;) {
    const v = left.find((v) => cornered(net, left, v) !== null);
    if (v === undefined) return left;
    left = left.filter((u) => u !== v);
  }
};

// Chapter 6: words of 8 letters 0 and 1. The shape is the length of the longest block.
export const L = 8;
export const shape = (w) => {
  let best = 0, run = 0;
  for (let i = 0; i < L; i++) (run = i && ((w >> i) & 1) === ((w >> (i - 1)) & 1) ? run + 1 : 1), (best = Math.max(best, run));
  return best;
};
export const many = range(L + 1).map((p) => range(1 << L).filter((w) => shape(w) === p).length);
/** pairs[p][q]: changes of one letter that lead from the shape p to the shape q. */
export const pairs = range(L + 1).map(() => Array(L + 1).fill(0));
for (const w of range(1 << L)) for (let i = 0; i < L; i++) pairs[shape(w)][shape(w ^ (1 << i))]++;
export const share = (p, q) => pairs[p][q] / (L * many[p]);
