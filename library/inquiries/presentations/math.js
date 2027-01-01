/** The mathematics of the pieces of "What the rim knows", without a page. */

// ---------- Trays of hexagons ----------
// The cell (i, j) is the cell number j in row i, both from 0. Corners are kept in whole
// numbers: x in halves of a cell's width, y in halves of its side, y downwards.
export const key = (p) => p.join();
export const tray = (n) => Array.from({ length: n }, (_, i) => Array.from({ length: i + 1 }, (_, j) => [i, j])).flat();
export const centre = ([i, j]) => [2 * j - i, 3 * i];
// The corners of a cell, beginning at the bottom one, and counterclockwise for the eye.
export const corners = (c) => {
  const [x, y] = centre(c);
  return [[x, y + 2], [x + 1, y + 1], [x + 1, y - 1], [x, y - 2], [x - 1, y - 1], [x - 1, y + 1]];
};
/** The letter of a step: up to the right is a, up to the left is b, straight up is silent. */
export function letter(p, q) {
  const dx = q[0] - p[0], dy = q[1] - p[1];
  if (dx === 0) return "";
  return dx === 1 ? (dy < 0 ? "a" : "B") : dy < 0 ? "b" : "A";
}
/** The rim of a patch without holes, once round, as a list of corners. The last is the first. */
export function rim(cells, from) {
  const next = new Map(), have = new Set();
  for (const c of cells) {
    const k = corners(c);
    for (let t = 0; t < 6; t += 1) have.add(`${key(k[t])}|${key(k[(t + 1) % 6])}`);
  }
  for (const e of have) {
    const [p, q] = e.split("|");
    if (!have.has(`${q}|${p}`)) next.set(p, q);
  }
  const start = from ? key(from) : key(corners(cells.reduce((m, c) => (c[0] > m[0] || (c[0] === m[0] && c[1] < m[1]) ? c : m)))[0]);
  const path = [start];
  do path.push(next.get(path.at(-1)));
  while (path.at(-1) !== start && path.length <= next.size + 1);
  return path.map((s) => s.split(",").map(Number));
}
export const wordOf = (path) => path.slice(1).map((q, t) => letter(path[t], q)).join("");
export const inverse = (w) => [...w].reverse().map((c) => (c === c.toLowerCase() ? c.toUpperCase() : c.toLowerCase())).join("");
export function reduce(w) {
  const out = [];
  for (const c of w) if (out.length && out.at(-1) === inverse(c)) out.pop();
  else out.push(c);
  return out.join("");
}

// The three kinds of bar and the two kinds of clover, from their first cell.
export const BARS = [[[0, 0], [0, 1], [0, 2]], [[0, 0], [1, 0], [2, 0]], [[0, 0], [1, 1], [2, 2]]];
export const CLOVERS = [[[0, 0], [1, 0], [1, 1]], [[0, 0], [0, 1], [1, 1]]];
export const at = (shape, [i, j]) => shape.map(([a, b]) => [i + a, j + b]);
export const place = (shapes, n) => {
  const have = new Set(tray(n).map(key));
  return shapes.flatMap((s, kind) => tray(n).map((c) => ({ kind, cells: at(s, c) })).filter((t) => t.cells.every((c) => have.has(key(c)))));
};
/** Can the tray be covered exactly? Returns the tiles, or null. */
export function cover(n, shapes, cells = tray(n)) {
  const have = new Set(cells.map(key)), all = shapes.flatMap((s) => cells.map((c) => at(s, c)).filter((t) => t.every((c) => have.has(key(c)))));
  const by = new Map(cells.map((c) => [key(c), []]));
  for (const t of all) for (const c of t) by.get(key(c)).push(t);
  const used = new Set(), out = [];
  const go = () => {
    let best = null, few = Infinity;
    for (const c of have) if (!used.has(c)) {
      const l = by.get(c).filter((t) => t.every((d) => !used.has(key(d))));
      if (l.length < few) { few = l.length; best = l; if (!few) return false; }
    }
    if (!best) return true;
    for (const t of best) {
      t.forEach((c) => used.add(key(c))); out.push(t);
      if (go()) return true;
      t.forEach((c) => used.delete(key(c))); out.pop();
    }
    return false;
  };
  return go() ? out : null;
}

// ---------- The second floor ----------
// Triangles and hexagons. The corners are the points x·(1, 0) + y·(1/2, √3/2) with whole x, y
// that are not both even. The triangles of a have the corners (1, 0), (1, 1), (0, 1), moved by
// even numbers, those of b the corners (1, 0), (2, -1), (1, -1). With y upwards, as in a book,
// a turns left round its triangles and b right. The pieces draw y downwards, and there, as the
// text says, a turns right and b turns left. `round` counts for the picture with y downwards.
export function step([x, y], c) {
  const kind = `${x & 1}${y & 1}`; // which of the three corners of its triangle
  const A = { "10": [0, 1], "11": [-1, 0], "01": [1, -1] }, Ai = { "11": [0, -1], "01": [1, 0], "10": [-1, 1] };
  const B = { "10": [1, -1], "01": [-1, 0], "11": [0, 1] }, Bi = { "10": [0, -1], "11": [1, 0], "01": [-1, 1] };
  const d = { a: A, A: Ai, b: B, B: Bi }[c][kind];
  return [x + d[0], y + d[1]];
}
export const flat = ([x, y]) => [x + y / 2, (y * Math.sqrt(3)) / 2];
export const walk = (w, p = [1, 0]) => [...w].reduce((l, c) => [...l, step(l.at(-1), c)], [p]);

/** The triangles and hexagons near a place, each as the list of its corners in the coordinates of `step`. `middle` finds their middles. */
export function fields(r) {
  const out = [];
  for (let m = -r; m <= r; m += 1) for (let n = -r; n <= r; n += 1) {
    const g = (l) => l.map(([x, y]) => [x + 2 * m, y + 2 * n]);
    out.push({ kind: "a", at: g([[1, 0], [1, 1], [0, 1]]) }, { kind: "b", at: g([[1, 0], [1, -1], [2, -1]]) });
    out.push({ kind: "six", at: g([[1, 0], [0, 1], [-1, 1], [-1, 0], [0, -1], [1, -1]]) });
  }
  return out;
}
/** How often a closed walk goes round a place, to the left for the eye as +1: y grows downwards on the screen. */
export function round(path, [cx, cy]) {
  let t = 0;
  for (let i = 1; i < path.length; i += 1) {
    const [a, b] = flat(path[i - 1]), [c, d] = flat(path[i]);
    const u = [a - cx, b - cy], v = [c - cx, d - cy];
    t += Math.atan2(u[0] * v[1] - u[1] * v[0], u[0] * v[0] + u[1] * v[1]);
  }
  return -Math.round(t / (2 * Math.PI)) || 0;
}
export const middle = (l) => { const f = l.map(flat); return [0, 1].map((k) => f.reduce((s, p) => s + p[k], 0) / f.length); };
/** The three counts of a closed walk: round the triangles of a, those of b, and the hexagons. */
export function counts(path) {
  const r = Math.max(...path.flat().map(Math.abs)) + 1, out = { a: 0, b: 0, six: 0 };
  for (const f of fields(r)) out[f.kind] += round(path, middle(f.at));
  return out;
}

/** The gold number: rounds about the triangles of b. */
export const gold = (w) => {
  const p = walk(w);
  return key(p[0]) === key(p.at(-1)) ? counts(p).b : null;
};

// ---------- Trays with bars and clovers ----------
/** The tiles that have the cell as their place: a bar its middle, an upright clover its upper cell, one on its head its lower one. */
export const placed = (what, [i, j]) => (what === "bar" ? BARS.map((s) => at(s, [i - s[1][0], j - s[1][1]])) : what === "up" ? [at(CLOVERS[0], [i, j])] : [at(CLOVERS[1], [i - 1, j - 1])]);
export const fits = (tile, n, tiles) => {
  const have = new Set(tray(n).map(key)), used = new Set(tiles.flatMap((t) => t.cells).map(key));
  return tile.every((c) => have.has(key(c)) && !used.has(key(c)));
};
/** Pressing a cell: lay a tile there, turn it, or take it away. What comes back is the new list and what happened. */
export function pressCell(what, cell, n, tiles) {
  const k = key(cell), old = tiles.findIndex((t) => key(t.place) === k && t.what === what);
  const rest = old < 0 ? tiles : tiles.filter((_, t) => t !== old), all = placed(what, cell);
  if (old < 0 && tiles.some((t) => t.cells.some((c) => key(c) === k))) return { tiles: tiles.filter((t) => !t.cells.some((c) => key(c) === k)), did: "taken" };
  for (let t = old < 0 ? 0 : tiles[old].turn + 1; t < all.length; t += 1) if (fits(all[t], n, rest)) return { tiles: [...rest, { what, place: cell, turn: t, cells: all[t] }], did: "laid" };
  return { tiles: rest, did: old < 0 ? "no room" : "taken" };
}
const some = (n, one, many = `${one}s`) => `${n} ${n === 1 ? one : many}`;
export function sayTray(n, tiles, did, mode = "bars") {
  const free = (n * (n + 1)) / 2 - 3 * tiles.length, bars = tiles.filter((t) => t.what === "bar").length, up = tiles.filter((t) => t.what === "up").length, down = tiles.length - bars - up;
  const first = did === "no room" ? "There is no room for it here. " : "";
  if (mode === "clovers") {
    const list = `${some(bars, "bar")}, ${some(up, "clover")} upright, ${down} on their heads.`;
    return first + (free ? `${list} ${some(free, "cell")} free.` : `The tray is full: ${list} ${up - down} more upright than on their heads.`);
  }
  if (mode === "middle" && free === 1) {
    const used = new Set(tiles.flatMap((t) => t.cells).map(key)), [i, j] = tray(n).find((c) => !used.has(key(c))), m = (n - 1) / 3;
    return i === 2 * m && j === m ? `${some(bars, "bar")}, and one cell is free. It is the middle one.` : `${some(bars, "bar")}, and one cell is free. It is not the middle one!`;
  }
  return first + (free ? `${some(bars, "bar")}. ${some(free, "cell")} free.` : `The tray is full, with ${some(bars, "bar")}.`);
}
/** Thirteen bars that cover the tray with eight rows, three cells twice. */
export const THIRTEEN = [[0, 0, 2], [1, 0, 2], [2, 0, 1], [3, 1, 0], [4, 3, 1], [4, 1, 0], [4, 4, 1], [5, 5, 2], [5, 4, 2], [5, 0, 0], [6, 0, 0], [7, 0, 0], [7, 3, 0]].map(([i, j, s]) => at(BARS[s], [i, j]));
export function sayThirteen(lifted) {
  const n = new Map(tray(8).map((c) => [key(c), 0]));
  THIRTEEN.forEach((b, t) => !lifted.has(t) && b.forEach((c) => n.set(key(c), n.get(key(c)) + 1)));
  const by = [0, 1, 2].map((k) => [...n.values()].filter((x) => x === k).length);
  return `${some(13 - lifted.size, "bar lies", "bars lie")} there. Covered once: ${by[1]}. Covered twice: ${by[2]}. Free: ${by[0]}.`;
}

/** One filling with clovers alone, for the trays that have one, as places for pressCell. */
export function clovers(n) {
  const c = [0, 2, 9, 11].includes(n % 12) ? cover(n, CLOVERS) : null;
  return c && c.map((cells) => { const up = cells[0][0] !== cells[1][0]; return { what: up ? "up" : "head", place: cells[up ? 0 : 2], turn: 0, cells }; });
}

// ---------- Two wheels ----------
/** Where the mark is after each of the four turns, for a rectangle w by h in hundredths. wheel 0 is both. */
export function mark(w, h) {
  let m = { wheel: 0, at: 0 };
  const out = [m], turn = (k, s) => {
    if (m.wheel === 0 || m.wheel === k) { const p = (((m.at + s) % 100) + 100) % 100; m = p ? { wheel: k, at: p } : { wheel: 0, at: 0 }; }
    out.push(m);
  };
  turn(1, w); turn(2, h); turn(1, -w); turn(2, -h);
  return out;
}
export const TURNS = ["The mark sits where the wheels touch.", "To the right: the first wheel has turned.", "Up: the second wheel has turned.", "To the left: the first wheel has turned back.", "Down: the second wheel has turned back."];
export function sayWheels(w, h, t) {
  const m = mark(w, h)[t];
  if (t < 4) return TURNS[t];
  return m.wheel ? "Down: the second wheel has turned back. The mark is not where it was. The round is over." : "Down: the second wheel has turned back. The mark is back at its place. The round is over.";
}

// ---------- Exchanging neighbours ----------
export const SWAPS = ["bbaaBBAA", "abABBAba", "aabAbbABBB", "aabbAAbaaBBBAA"];
export const swap = (w, i) => reduce(w.slice(0, i) + w[i + 1] + w[i] + w.slice(i + 2));
export const board = (w) => [...w].reduce((l, c) => { const [x, y] = l.at(-1), d = { a: [1, 0], A: [-1, 0], b: [0, 1], B: [0, -1] }[c]; return [...l, [x + d[0], y + d[1]]]; }, [[0, 0]]);
/** How often the walk goes round each square, keyed by its lower left corner. */
export function squares(path) {
  const n = new Map(), xs = path.map((p) => p[0]), ys = path.map((p) => p[1]);
  for (let x = Math.min(...xs); x < Math.max(...xs); x += 1) for (let y = Math.min(...ys); y < Math.max(...ys); y += 1) {
    let k = 0;
    for (let i = 1; i < path.length; i += 1) { const [p, q] = [path[i - 1], path[i]]; if (p[0] === q[0] && p[0] > x && Math.min(p[1], q[1]) === y) k += q[1] - p[1]; }
    if (k) n.set(key([x, y]), k);
  }
  return n;
}
/** At least so many squares are needed, for each of them changes one of these numbers by 1. In general this
 * is only a lower bound: for abABaabABAbaaBAA it is 0. For the words in SWAPS it is reached: see check.mjs. */
export const least = (w) => [...squares(board(w)).values()].reduce((s, k) => s + Math.abs(k), 0);
export function saySwap(first, w, cost) {
  const n = least(first), so = `${some(cost, "square")} laid.`;
  if (w) return `${so} ${some(w.length, "letter")} left.`;
  return cost === n ? `${so} The word is gone, and fewer squares are not enough.` : `${so} The word is gone, but ${n} would have been enough.`;
}

// ---------- The rule of eight ----------
export const RULE = "abABcdCD";
const RINGS = [RULE, inverse(RULE)].map((r) => r + r);
/** The longest piece of the rule, in a ring, that stands in w from the place i on, at most the whole rule. */
export function run(w, i) {
  let best = { n: 0 };
  for (const r of RINGS) for (let k = 0; k < 8; k += 1) {
    let n = 0;
    while (n < 8 && i + n < w.length && w[i + n] === r[k + n]) n += 1;
    if (n > best.n) best = { n, rest: r.slice(k + n, k + 8) };
  }
  return best;
}
export const shorten = (w, i) => { const { n, rest } = run(w, i); return n < 5 ? null : reduce(w.slice(0, i) + inverse(rest) + w.slice(i + n)); };
export const WORDS = { one: "abbABcdCDBcddCDabABD", two: "abABabAB", three: "abABdcDC" };
export function sayShort(w, i, was) {
  if (!w) return `The word is gone, with ${some(was, "rule")}. It follows.`;
  const longest = Math.max(...[...w].map((_, k) => run(w, k).n)), n = i === undefined ? 0 : run(w, i).n;
  const stuck = longest < 5 ? ` No piece of five stands anywhere in it.` : "";
  return `${i === undefined ? "" : `From this letter on only ${some(n, "letter")} of the rule ${n === 1 ? "stands" : "stand"} in a row. `}${some(w.length, "letter")}, ${some(was, "rule")} used.${stuck}`;
}

// ---------- Streets ----------
export const sayStreets = (n) => `The rim has ${4 * n + 4} letters. The floor has ${2 * (2 ** n - 1)} tiles in ${2 * n} streets. The longest street has ${2 ** (n - 1)}.`;

// ---------- Eight tiles round a corner, and two mirror images ----------
// The ends of the letters round an inner corner: 0 is the beginning of a letter, 1 its end.
export const SPOKES = ["b1", "a0", "d0", "c1", "d1", "c0", "b0", "a1"];
const out = (e) => (e[1] === "0" ? e[0] : e[0].toUpperCase());
/** The word round the petal between the spokes j and j + 1, to the left, from the inner corner on. */
export function petal(j) {
  const k = RULE.indexOf(out(SPOKES[j]));
  return RULE.slice(k) + RULE.slice(0, k);
}
export const arrives = (j) => inverse(out(SPOKES[(j + 1) % 8]));
/** Two octagons with the common edge a: both read to the left, from this edge on. */
export const MIRROR = [RULE, inverse(RULE.slice(1)) + "A"].map((w, i) => (i ? w.at(-1) + w.slice(0, -1) : w));
