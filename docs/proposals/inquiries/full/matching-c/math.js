// The mathematics behind the pieces, without a page, so that check.mjs can test it.

/** A board without its burnt squares: the squares with an even sum on the left, the others on the right. */
export function board(rows, cols, holes = []) {
  const burnt = new Set(holes.map((h) => h.join()));
  const left = [], right = [], at = {};
  for (let r = 0; r < rows; r++) for (let c = 0; c < cols; c++) if (!burnt.has(`${r},${c}`)) at[`${r},${c}`] = ((r + c) % 2 ? right : left).push([r, c]) - 1;
  const next = ([r, c]) => [[r - 1, c], [r + 1, c], [r, c - 1], [r, c + 1]].map((p) => at[p.join()]).filter((i) => i !== undefined);
  return { left, right, lists: left.map(next) };
}

/** Whom does somebody left over reach, if each holder of a wanted candidate is asked in turn? Ends at a free candidate, or with an obstacle. */
export function ask(lists, mate, from) {
  const holder = new Map(mate.map((b, a) => [b, a]).filter(([b]) => b >= 0));
  const people = [from], by = new Map(); // by: candidate -> who named it first
  for (let i = 0; i < people.length; i++)
    for (const b of lists[people[i]]) {
      if (by.has(b)) continue;
      by.set(b, people[i]);
      if (!holder.has(b)) return { people, by, free: b };
      people.push(holder.get(b));
    }
  return { people, by, free: -1 };
}
/** Everybody on the way to the free candidate moves on by one. */
export function shift(mate, { by, free }, from) {
  const now = [...mate];
  for (let b = free; b >= 0; ) {
    const a = by.get(b), old = now[a];
    now[a] = b;
    if (a === from) break;
    b = old;
  }
  return now;
}
/** A largest matching between two sides, and what proves that it is one. */
export function match(lists) {
  let mate = lists.map(() => -1);
  let stuck = null;
  lists.forEach((_, a) => {
    const s = ask(lists, mate, a);
    if (s.free >= 0) mate = shift(mate, s, a);
  });
  lists.forEach((_, a) => {
    if (mate[a] < 0 && !stuck) stuck = ask(lists, mate, a);
  });
  return { mate, size: mate.filter((b) => b >= 0).length, obstacle: stuck && [...stuck.people].sort((x, y) => x - y) };
}
/** Few lines that meet every good square: the rows not reached from a free row, and the columns reached. */
export function lines(lists, mate) {
  const rows = new Set(), cols = new Set();
  mate.forEach((b, a) => {
    if (b >= 0) return;
    const s = ask(lists, mate, a);
    s.people.forEach((x) => rows.add(x));
    [...s.by.keys()].forEach((x) => cols.add(x));
  });
  return { rows: lists.map((_, a) => a).filter((a) => !rows.has(a)), cols: [...cols].sort((x, y) => x - y) };
}

/** Thirteen piles of four; mate[pile] = rank. Takes one choice after the other away. */
export function rounds(piles) {
  const left = piles.map((p) => [...p]);
  const all = [];
  while (left[0].length) {
    const { mate } = match(left.map((p) => [...new Set(p)]));
    all.push(mate);
    mate.forEach((rank, i) => left[i].splice(left[i].indexOf(rank), 1));
  }
  return all;
}

/** Determinant with remainders modulo a prime. */
export function det(table, p) {
  const m = table.map((r) => r.map((x) => ((x % p) + p) % p));
  const inverse = (x) => {
    let r = 1;
    for (let e = p - 2, b = x; e; e = Math.floor(e / 2), b = (b * b) % p) if (e % 2) r = (r * b) % p;
    return r;
  };
  let d = 1;
  for (let i = 0; i < m.length; i++) {
    const k = m.findIndex((r, j) => j >= i && r[i]);
    if (k < 0) return 0;
    if (k !== i) ([m[i], m[k]] = [m[k], m[i]]), (d = p - d);
    d = (d * m[i][i]) % p;
    const inv = inverse(m[i][i]);
    for (let j = i + 1; j < m.length; j++) {
      const f = (m[j][i] * inv) % p;
      for (let c = i; f && c < m.length; c++) m[j][c] = (m[j][c] + (p - f) * m[i][c]) % p;
    }
  }
  return d % p;
}

/** A largest matching in one crowd of at most 20, by trying: mate[v] or -1. `next[v]` lists the acquaintances. */
export function crowdMatch(next, gone = []) {
  const n = next.length, seen = new Map();
  const best = (left) => {
    if (!left) return [];
    if (seen.has(left)) return seen.get(left);
    const v = 31 - Math.clz32(left & -left);
    const rest = left & ~(1 << v);
    let top = best(rest);
    for (const w of next[v]) {
      if (!(rest & (1 << w))) continue;
      const t = best(rest & ~(1 << w));
      if (t.length + 1 > top.length) top = [[v, w], ...t];
    }
    seen.set(left, top);
    return top;
  };
  let all = (1 << n) - 1;
  for (const v of gone) all &= ~(1 << v);
  return best(all);
}
/** The pieces that are left when some have gone. */
export function parts(next, gone = []) {
  const been = new Set(gone), out = [];
  next.forEach((_, v) => {
    if (been.has(v)) return;
    const piece = [v];
    been.add(v);
    for (const x of piece) for (const y of next[x]) if (!been.has(y)) been.add(y), piece.push(y);
    out.push(piece);
  });
  return out;
}

/** Two matchings of the points 0..n-1 laid over each other: the pieces, as { points, closed, ahead } where ahead = lines of the second minus lines of the first. */
export function overlay(one, two) {
  const next = one.map((_, v) => [one[v], two[v]].filter((w) => w >= 0));
  return parts(next).map((points) => {
    const a = points.filter((v) => one[v] >= 0).length / 2, b = points.filter((v) => two[v] >= 0).length / 2;
    return { points, ahead: b - a, closed: points.length > 1 && points.every((v) => one[v] >= 0 && two[v] >= 0), same: points.length === 2 && one[points[0]] === points[1] && two[points[0]] === points[1] };
  });
}

/** The answer of the player with the plan. `pairs` is a largest matching of the board. */
export const answer = (pairs, at) => pairs.find((p) => p.includes(at))?.find((v) => v !== at) ?? -1;
export function boardGraph(rows, cols, holes = []) {
  const burnt = new Set(holes.map((h) => h[0] * cols + h[1]));
  return Array.from({ length: rows * cols }, (_, v) => {
    if (burnt.has(v)) return [];
    const r = Math.floor(v / cols), c = v % cols;
    const at = [];
    if (r) at.push(v - cols);
    if (r < rows - 1) at.push(v + cols);
    if (c) at.push(v - 1);
    if (c < cols - 1) at.push(v + 1);
    return at.filter((w) => !burnt.has(w));
  });
}

/** Sixteen people: one in the middle, and three groups of five. */
export const sixteen = (() => {
  const next = Array.from({ length: 16 }, () => []);
  const tie = (a, b) => (next[a].push(b), next[b].push(a));
  for (let g = 0; g < 3; g++) {
    const [a, b, c, d, e] = [1, 2, 3, 4, 5].map((i) => 5 * g + i);
    tie(0, a);
    for (const [x, y] of [[a, d], [a, e], [b, c], [b, d], [b, e], [c, d], [c, e]]) tie(x, y);
  }
  return next;
})();

/** The twenty triangles of the icosahedron, drawn on the plane; the last one is what lies outside. */
export const ico = (() => {
  const g = (1 + Math.sqrt(5)) / 2;
  const v = [];
  for (const s of [1, -1]) for (const t of [g, -g]) v.push([0, s, t], [s, t, 0], [t, 0, s]);
  const d = (a, b) => Math.hypot(...a.map((x, i) => x - b[i]));
  const faces = [];
  for (let i = 0; i < 12; i++) for (let j = i + 1; j < 12; j++) for (let k = j + 1; k < 12; k++) if ([[i, j], [j, k], [i, k]].every(([a, b]) => d(v[a], v[b]) < 2.01)) faces.push([i, j, k]);
  const out = faces.shift();
  faces.push(out);
  // look through the outer triangle: its middle is the pole
  const mid = [0, 1, 2].map((i) => out.reduce((s, a) => s + v[a][i], 0)), len = (x) => Math.hypot(...x), unit = (x) => x.map((y) => y / len(x));
  const cross = (a, b) => [a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0]], dot = (a, b) => a.reduce((s, x, i) => s + x * b[i], 0);
  const z = unit(mid), first = v[out[0]], x = unit(first.map((c, i) => c - dot(first, z) * z[i])), y = cross(z, x);
  // four rings of three corners; the rings are set by hand so that no triangle gets too small
  const flat = v.map((p) => {
    const u = unit(p), h = dot(u, z), k = (h > 0.5 ? 3.7 : h > 0 ? 1.35 : h > -0.5 ? 1.2 : 0.55) / Math.hypot(dot(u, x), dot(u, y));
    return [dot(u, y) * k, -dot(u, x) * k];
  });
  const next = faces.map((f) => faces.map((h, i) => [h, i]).filter(([h]) => h !== f && h.filter((a) => f.includes(a)).length === 2).map(([, i]) => i));
  return { faces, flat, next };
})();

/** A timetable in full hours: hours[person][machine], all rows and columns with one sum. Gives blocks { hours, mate }. */
export function timetable(hours) {
  const t = hours.map((r) => [...r]), out = [];
  while (t[0].some((x) => x)) {
    const { mate } = match(t.map((r) => r.map((x, i) => (x ? i : -1)).filter((i) => i >= 0)));
    const h = Math.min(...mate.map((b, a) => t[a][b]));
    mate.forEach((b, a) => (t[a][b] -= h));
    out.push({ hours: h, mate });
  }
  return out;
}

export const boards = {
  corners: [[0, 0], [7, 7]],
  six: [[0, 3], [1, 2], [2, 1], [5, 5], [6, 6], [7, 7]],
  eight: [[2, 7], [1, 5], [0, 0], [4, 4], [6, 5], [3, 3], [4, 5], [7, 2]],
};

/** Six people, their lists, and whom they hold when the asking begins. */
export const people = {
  one: { lists: [[0, 1], [1, 2, 0], [2, 3], [3, 1, 4], [4, 5], [0, 2]], mate: [0, 1, 2, 3, 4, -1] },
  two: { lists: [[0, 1], [1, 2], [0, 2], [1, 0], [2, 3, 4, 5], [4, 5]], mate: [0, 1, 2, -1, 3, 4] },
};
/** Boards for the rooks: size and burnt squares. */
const block = (r, c) => Array.from({ length: r * c }, (_, i) => [Math.floor(i / c), i % c]);
export const rookBoards = {
  two: { n: 2, burnt: [[1, 1]] },
  block: { n: 5, burnt: block(3, 3) },
  repaired: { n: 5, burnt: block(3, 3).filter(([r, c]) => r !== 1 || c !== 1) },
};
export const goodLists = (n, burnt) => Array.from({ length: n }, (_, r) => Array.from({ length: n }, (_, c) => c).filter((c) => !burnt.some((b) => b[0] === r && b[1] === c)));

/** The move of the coin that wins, if there is one: to a square that some largest matching of the rest leaves out. */
export function coinMove(next, been, at) {
  const free = next[at].filter((w) => !been.has(w));
  const size = (gone) => {
    // all boards have two sides: a side is the parity of the distance from the first point
    const side = next.map(() => -1);
    next.forEach((_, s) => {
      if (side[s] >= 0) return;
      side[s] = 0;
      const q = [s];
      for (const x of q) for (const y of next[x]) if (side[y] < 0) (side[y] = 1 - side[x]), q.push(y);
    });
    return match(next.map((l, v) => (side[v] || gone.has(v) ? [] : l.filter((w) => !gone.has(w))))).size;
  };
  const all = size(been);
  return free.find((w) => size(new Set([...been, w])) === all) ?? free[Math.floor(Math.random() * free.length)] ?? -1;
}

/** Two matchings of points on a table, the second larger than the first, out of short lines. */
export function twoAnswers(at, reach, random = Math.random) {
  const near = [];
  at.forEach((a, i) => at.forEach((b, j) => j > i && Math.hypot(a[0] - b[0], a[1] - b[1]) < reach && near.push([i, j])));
  const some = (most) => {
    const mate = at.map(() => -1);
    let n = 0;
    for (const [i, j] of near.map((e) => [random(), e]).sort((x, y) => x[0] - y[0]).map((e) => e[1])) if (n < most && mate[i] < 0 && mate[j] < 0) (mate[i] = j), (mate[j] = i), n++;
    return [mate, n];
  };
  for (;;) {
    const [one, a] = some(4), [two, b] = some(at.length);
    if (b > a && overlay(one, two).some((p) => p.closed && !p.same)) return [one, two];
  }
}
/** Exchanges the two colours on one piece. */
export function exchange(one, two, points) {
  const a = [...one], b = [...two];
  for (const v of points) (a[v] = two[v]), (b[v] = one[v]);
  return [a, b];
}
