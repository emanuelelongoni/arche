// The mathematics of the pieces, without a page.

// 1. Votes. T[i][j] is true if i is taken from the pair {i, j}.
export const vote = (n, takes) => {
  const T = Array.from({ length: n }, () => Array(n).fill(false));
  for (let i = 0; i < n; i++) for (let j = i + 1; j < n; j++) (T[i][j] = !!takes(i, j)), (T[j][i] = !T[i][j]);
  return T;
};
/** Seats round a table: each is taken before the next m = (n-1)/2. For an even n from 6 on, a table of three and one with the rest. */
export const table = (n) => {
  const ring = (k) => (i, j) => (j - i + k) % k <= (k - 1) / 2;
  if (n % 2) return vote(n, ring(n));
  if (n < 6) return vote(n, (i, j) => (i === 0 && j === n - 1 ? false : true));
  return vote(n, (i, j) => (j < 3 ? ring(3)(i, j) : i < 3 ? true : ring(n - 3)(i - 3, j - 3)));
};
export const score = (T) => T.map((r) => r.filter(Boolean).length);
/** All exchanges that keep every decision right. */
export const symmetries = (T) => {
  const n = T.length, out = [];
  const go = (p) => {
    const i = p.length;
    if (i === n) return void out.push(p);
    for (let x = 0; x < n; x++) if (!p.includes(x) && p.every((y, j) => T[j][i] === T[y][x])) go([...p, x]);
  };
  go([]);
  return out;
};
/** What stays in place under all of them. */
export const still = (T) => {
  const all = symmetries(T);
  return T.map((_, i) => i).filter((i) => all.every((p) => p[i] === i));
};
/** The group with the most votes, and the rule for four things. */
export const top = (T, among = T.map((_, i) => i)) => {
  const v = among.map((i) => among.filter((j) => T[i][j]).length), m = Math.max(...v);
  return among.filter((_, k) => v[k] === m);
};
export const four = (T, among = [0, 1, 2, 3]) => {
  const M = top(T, among);
  if (M.length === 1) return M[0];
  if (M.length === 2) return T[M[0]][M[1]] ? M[0] : M[1];
  return among.find((i) => !M.includes(i));
};
/** Six or eight things, with decisions for pairs (T) and for triples (three(a, b, c) names one of them). */
export const byGroups = (T, three) => {
  const n = T.length, M = top(T), rest = T.map((_, i) => i).filter((i) => !M.includes(i));
  const take = (s) => (s.length === 1 ? s[0] : s.length === 2 ? (T[s[0]][s[1]] ? s[0] : s[1]) : s.length === 3 ? three(...s) : s.length === 4 ? four(T, s) : null);
  return M.length <= 3 || (n === 8 && M.length === 4) ? take(M) : take(rest);
};

// 2. The lamp. Corners of the cube are the numbers 0 to 7, switches the bits.
export const edges = (n) => Array.from({ length: 2 ** n }, (_, p) => p).flatMap((p) => Array.from({ length: n }, (_, k) => [p, p ^ (1 << k)]).filter(([a, b]) => a < b));
export const wrong = (on, n = 3) => edges(n).filter(([a, b]) => on[a] === on[b]);
/** Plans for First: from the row so far to the next switches. */
export const plans = {
  steady: () => [1, 0],
  mirror: (row) => (row.length ? [1 - row.at(-1), row.at(-1)] : [1]),
  counter: (row) => {
    const up = row.reduce((a, b) => a + b, 0);
    return Array.from({ length: (up % 3) + 1 }, (_, i) => (up + i) % 2);
  },
};
export const differ = (a, b) => Array.from({ length: Math.min(a.length, b.length) }, (_, i) => i).filter((i) => a[i] !== b[i]);

// 3. Names. A part of {1, ..., n} is a number whose bit k stands for k + 1. name(part) is an element.
export const climb = (name, n = 3) => {
  const parts = [0], got = [];
  for (;;) {
    const x = name(parts.at(-1));
    if (got.includes(x)) return { parts, got, x, small: parts[got.indexOf(x)], large: parts.at(-1) };
    got.push(x);
    parts.push(parts.at(-1) | (1 << (x - 1)));
    if (got.length > n) throw Error("more elements than there are");
  }
};

// 4. The forecaster. Histories of m moments, the simple ones first: few changes, then dark ones first.
export const histories = (m) => {
  const all = Array.from({ length: 2 ** m }, (_, v) => Array.from({ length: m }, (_, i) => (v >> (m - 1 - i)) & 1));
  const changes = (h) => h.filter((x, i) => i && x !== h[i - 1]).length;
  return all.map((h, v) => [changes(h), v, h]).sort((a, b) => a[0] - b[0] || a[1] - b[1]).map((x) => x[2]);
};
export const believe = (list, past) => list.findIndex((h) => past.every((x, i) => h[i] === x));

// 5. The railway. Places: "c", towns "0", "1", ..., stations "0.0", "0.1", ...
export const railway = (sizes) => sizes.flatMap((k, t) => Array.from({ length: k }, (_, s) => `${t}.${s}`)).flatMap((s) => [[s.split(".")[0], s], [s, "c"]]);
export const places = (lines) => [...new Set(lines.flat())];
export const reach = (from, lines) => {
  const seen = new Set([from]);
  for (let more = true; more; ) {
    more = false;
    for (const [a, b] of lines) if (seen.has(a) !== seen.has(b)) seen.add(a), seen.add(b), (more = true);
  }
  return seen;
};
/** The lines that lie on some round trip. */
export const onTrips = (lines) => lines.filter((l) => reach(l[0], lines.filter((m) => m !== l)).has(l[1]));
/** The station from which the only way of each town to the capital begins. */
export const chosen = (lines, towns) =>
  Array.from({ length: towns }, (_, t) => lines.filter((l) => l[0] === `${t}` && reach(l[1], lines.filter((m) => m !== l)).has("c")).map((l) => l[1]));
/** The rule for a net whose places are 1 to n: keep the line to the first neighbour that is nearer to 1. */
export const homeward = (n, lines) => {
  const next = (p) => lines.filter((l) => l.includes(p)).map(([a, b]) => (a === p ? b : a)), far = { 1: 0 };
  for (let q = [1]; q.length; ) {
    const p = q.shift();
    for (const x of next(p)) if (!(x in far)) (far[x] = far[p] + 1), q.push(x);
  }
  return Array.from({ length: n - 1 }, (_, i) => i + 2).map((p) => [Math.min(...next(p).filter((x) => far[x] === far[p] - 1)), p]);
};

// 6. Arrows. +1 points to the right, -1 to the left. The row goes on on both sides with people who have found their partners.
export const couples = (row) => {
  const open = [], pairs = [], rest = [];
  row.forEach((a, i) => (a > 0 ? open.push(i) : open.length ? pairs.push([open.pop(), i]) : rest.push(i)));
  return { pairs, rest: [...rest, ...open].sort((a, b) => a - b) };
};
/** isA(i) says to which crowd the person i belongs. The answer: "couples", or the direction in which each of A goes. */
export const decide = (row, isA) => {
  const { pairs, rest } = couples(row);
  if (!rest.length) return { pairs, rest, how: "couples", way: 0 };
  const left = rest.filter((i) => row[i] < 0), right = rest.filter((i) => row[i] > 0);
  if (!left.length || !right.length) return { pairs, rest, how: "same", way: left.length ? -1 : 1 };
  const gap = [left.at(-1), right[0]];
  return { pairs, rest, how: "gap", gap, way: isA(gap[0]) ? 1 : -1 };
};
