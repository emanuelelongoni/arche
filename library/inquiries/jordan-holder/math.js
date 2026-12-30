// The mathematics behind the pieces, without a page, so that check.mjs can test it.

// ---- The heap: a list of sizes
export const split = (heaps, i, a) => [...heaps.slice(0, i), a, heaps[i] - a, ...heaps.slice(i + 1)];

// ---- The row of signs 0, 1, 2 and the three tables
export const tables = {
  sum: (x, y) => (x + y) % 3,
  large: (x, y) => Math.max(x, y),
  // 1 beats 0, 2 beats 1, and 0 beats 2
  beats: (x, y) => (x === y ? x : (x + 1) % 3 === y ? y : x),
};
export const together = (row, i, table) => [...row.slice(0, i), tables[table](row[i], row[i + 1]), ...row.slice(i + 2)];
/** All last signs that are possible for a row. */
export const ends = (row, table) => (row.length === 1 ? new Set(row) : new Set(row.slice(1).flatMap((_, i) => [...ends(together(row, i, table), table)])));
export const isAssociative = (table) => [0, 1, 2].every((x) => [0, 1, 2].every((y) => [0, 1, 2].every((z) => tables[table](tables[table](x, y), z) === tables[table](x, tables[table](y, z)))));

// ---- Sand on a board with n columns, as one long list; high = 4 on a board
export const fall = (sand, n, i) => {
  const out = [...sand], x = i % n, y = Math.floor(i / n);
  out[i] -= 4;
  if (x > 0) out[i - 1]++;
  if (x < n - 1) out[i + 1]++;
  if (y > 0) out[i - n]++;
  if (i + n < sand.length) out[i + n]++;
  return out;
};
export const tooHigh = (sand, high = 4) => sand.flatMap((v, i) => (v >= high ? [i] : []));
export const heapsOfSand = [
  [1, 2, 3, 2, 3, 6, 3, 1, 2, 3, 5, 2, 1, 3, 2, 3],
  [0, 3, 3, 0, 3, 4, 4, 3, 3, 3, 3, 3, 0, 3, 3, 0],
];
// ---- Coins on a row of places
export const push = (row, i) => row.map((v, j) => (j === i ? v - 2 : Math.abs(j - i) === 1 ? v + 1 : v));

// ---- The motions of the hexagon: the groups on the ways down, with the elements as pairs [turn by 60 degrees k times, reflected or not]
const six = [0, 1, 2, 3, 4, 5];
export const groups = {
  all: { name: "all twelve", size: 12, has: six.flatMap((k) => [[k, 0], [k, 1]]), at: [300, 50] },
  turns: { name: "six turns", size: 6, has: six.map((k) => [k, 0]), at: [130, 170] },
  one: { name: "triangle 1", size: 6, has: [0, 2, 4].flatMap((k) => [[k, 0], [k, 1]]), at: [330, 170] },
  two: { name: "triangle 2", size: 6, has: [0, 2, 4].flatMap((k) => [[k, 0], [k + 1, 1]]), at: [510, 170] },
  thirds: { name: "three turns", size: 3, has: [0, 2, 4].map((k) => [k, 0]), at: [330, 300] },
  half: { name: "half turn", size: 2, has: [[0, 0], [3, 0]], at: [130, 300] },
  nothing: { name: "1", size: 1, has: [[0, 0]], at: [240, 415] },
};
export const steps = [["all", "turns"], ["all", "one"], ["all", "two"], ["turns", "thirds"], ["turns", "half"], ["one", "thirds"], ["two", "thirds"], ["thirds", "nothing"], ["half", "nothing"]];
export const next = (g) => steps.flatMap(([a, b]) => (a === g ? [b] : []));
export const waysDown = (g = "all") => (g === "nothing" ? [[g]] : next(g).flatMap((h) => waysDown(h).map((w) => [g, ...w])));
export const piecesOf = (way) => way.slice(1).map((h, i) => groups[way[i]].size / groups[h].size);

/** The number of elements of (H_i ∩ K_j) / (H_i ∩ K_{j+1})(H_{i+1} ∩ K_j), for all i and j. */
export const refine = (H, K) => {
  const both = (a, b) => groups[a].has.filter((x) => groups[b].has.some((y) => `${x}` === `${y}`)).length;
  return H.slice(1).map((h, i) => K.slice(1).map((k, j) => (both(H[i], K[j]) * both(h, k)) / (both(H[i], k) * both(h, K[j]))));
};

// ---- Two digits from 0 to 2: what is added to the tens, as a list of nine
export const carries = { usual: [0, 0, 0, 0, 0, 1, 0, 1, 1], zeros: [0, 0, 0, 0, 0, 0, 0, 0, 0] };
/** The sums a + b + d whose brackets matter, with the tens digits of (a + b) + d and of a + (b + d). */
export const misfits = (c) => {
  const at = (a, b) => c[3 * (a % 3) + (b % 3)], out = [];
  for (let a = 0; a < 3; a++) for (let b = 0; b < 3; b++) for (let d = 0; d < 3; d++) {
    const l = (at(a, b) + at(a + b, d)) % 3, r = (at(b, d) + at(a, b + d)) % 3;
    if (l !== r) out.push([a, b, d, l, r]);
  }
  return out;
};
/** 01, 01 + 01, ... as [tens, units], until the units digit is 0 and adding changes nothing. */
export const walk = (c) => {
  const out = [[0, 1]], e = (3 - c[0]) % 3;
  while (!(out.at(-1)[1] === 0 && out.at(-1)[0] === e)) { const [x, a] = out.at(-1); out.push([(x + c[3 * a + 1]) % 3, (a + 1) % 3]); }
  return out;
};

// ---- The table for two
export const puzzles = [
  { rows: [12, 35], columns: [20, 21], allowed: () => true },
  { rows: [30, 77], columns: [42, 55], allowed: () => true },
  { rows: [9, 49], columns: [21, 21], allowed: (d) => d % 4 === 1 },
];
export const choices = (p, row) => Array.from({ length: p.rows[row] }, (_, i) => i + 1).filter((d) => p.rows[row] % d === 0 && p.allowed(d));
export const fits = (p, [x, y, z, w]) => [x * y === p.rows[0], z * w === p.rows[1], x * z === p.columns[0], y * w === p.columns[1]];
