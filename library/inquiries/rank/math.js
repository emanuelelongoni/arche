// The mathematics behind the pieces, without a page, so that check.mjs can test it.

/* The coffee: a table u_i v_j, and what can be calculated from the places that were seen. */
export const coffee = { u: [2, 3, 5, 4], v: [3, 1, 4, 2, 6] };
/** `seen` holds names like "2 3". Gives, for each row and column, the number of its piece. */
export function islands(seen, m = 4, n = 5) {
  const at = Array.from({ length: m + n }, (_, i) => i);
  for (const s of seen) {
    const [i, j] = s.split(" ").map(Number), a = at[i], b = at[m + j];
    if (a !== b) at.forEach((x, k) => x === b && (at[k] = a));
  }
  return at;
}
export const known = (seen, i, j) => {
  const at = islands(seen);
  return at[i] === at[4 + j];
};

/* Fractions, exact, as [numerator, denominator]. */
const gcd = (a, b) => (b ? gcd(b, a % b) : Math.abs(a));
export const frac = (a, b = 1) => {
  const g = gcd(a, b) || 1, s = b < 0 ? -1 : 1;
  return [(s * a) / g || 0, (s * b) / g];
};
export const minus = ([a, b], [c, d]) => frac(a * d - c * b, b * d);
export const times = ([a, b], [c, d]) => frac(a * c, b * d);
export const over = ([a, b], [c, d]) => frac(a * d, b * c);
const whole = (rows) => rows.map((r) => r.map((x) => frac(x)));
export const tables = {
  sum: { name: "$i+j$", rows: whole([1, 2, 3, 4].map((i) => [1, 2, 3, 4].map((j) => i + j))) },
  squares: { name: "$(i+j)^2$", rows: whole([1, 2, 3, 4].map((i) => [1, 2, 3, 4].map((j) => (i + j) ** 2))) },
  board: { name: "Chessboard", rows: whole([0, 1, 2, 3].map((i) => [0, 1, 2, 3].map((j) => (i + j + 1) % 2))) },
  any: { name: "Some numbers", rows: whole([[1, 0, 2, 1], [2, 1, 0, 3], [0, 1, 1, 1], [1, 2, 0, 1]]) },
};
/** Takes away the product table through the place (p, q). */
export const strip = (rows, p, q) => rows.map((r, i) => r.map((x, j) => minus(x, over(times(rows[i][q], rows[p][j]), rows[p][q]))));
export const empty = (rows) => rows.every((r) => r.every(([a]) => a === 0));

/* Clubs: each club is a list of 0 and 1. */
export const shared = (a, b) => a.reduce((s, x, i) => s + x * b[i], 0);
/** The first rule that is broken, or null. */
export function broken(clubs) {
  for (let i = 0; i < clubs.length; i++) if (shared(clubs[i], clubs[i]) % 2 === 0) return { size: i };
  for (let i = 0; i < clubs.length; i++) for (let j = 0; j < i; j++) if (shared(clubs[i], clubs[j]) % 2) return { pair: [j, i] };
  return null;
}

/* Lamps in a square of n by n; button and lamp k = row * n + column. A pattern is a list of 0 and 1. */
export const near = (n, k) => {
  const x = k % n, y = Math.floor(k / n);
  return [k, ...(x ? [k - 1] : []), ...(x < n - 1 ? [k + 1] : []), ...(y ? [k - n] : []), ...(y < n - 1 ? [k + n] : [])];
};
export const light = (n, buttons) => {
  const on = Array(n * n).fill(0);
  buttons.forEach((b, k) => b && near(n, k).forEach((i) => (on[i] ^= 1)));
  return on;
};
/** Solves A x = b with 1 + 1 = 0. Gives { x, silent }, and x is null if b cannot be reached. */
export function solve(n, b) {
  const N = n * n, rows = Array.from({ length: N }, (_, i) => {
    const r = Array(N + 1).fill(0);
    near(n, i).forEach((k) => (r[k] = 1));
    r[N] = b[i];
    return r;
  });
  const lead = [];
  let r = 0;
  for (let c = 0; c < N; c++) {
    const p = rows.findIndex((row, i) => i >= r && row[c]);
    if (p < 0) continue;
    [rows[r], rows[p]] = [rows[p], rows[r]];
    rows.forEach((row, i) => i !== r && row[c] && row.forEach((_, j) => (row[j] ^= rows[r][j])));
    lead.push(c);
    r++;
  }
  const free = [...Array(N).keys()].filter((c) => !lead.includes(c));
  const silent = free.map((f) => {
    const s = Array(N).fill(0);
    s[f] = 1;
    lead.forEach((c, i) => (s[c] = rows[i][f]));
    return s;
  });
  const ok = rows.slice(r).every((row) => !row[N]), x = Array(N).fill(0);
  lead.forEach((c, i) => (x[c] = rows[i][N]));
  return { x: ok ? x : null, silent };
}

/* A picture with 48 rows and 48 columns, 0 black and 1 white: a house on a hill, a moon, water. */
export const SIDE = 48;
export function scene() {
  const n = SIDE, A = [];
  for (let i = 0; i < n; i++) {
    const row = [];
    for (let j = 0; j < n; j++) {
      const hill = 33 - 7 * Math.exp(-(((j - 17) / 11) ** 2));
      let g = 0.16 + 0.42 * (i / n); // the sky
      if ((i - 9) ** 2 + (j - 38) ** 2 < 26) g = 0.97; // the moon
      if ((i - 7.5) ** 2 + (j - 40.5) ** 2 < 17) g = 0.16 + 0.42 * (i / n);
      if (i > hill) g = 0.2 + 0.1 * Math.sin(j / 3); // the ground
      if (j >= 11 && j <= 24 && i >= 17 && i <= 28) g = 0.72; // the house
      if (i >= 9 && i < 17 && Math.abs(j - 17.5) <= (i - 9) * 1.15 + 1) g = 0.38; // the roof
      if (j >= 13 && j <= 15 && i >= 20 && i <= 22) g = 1;
      if (j >= 20 && j <= 22 && i >= 20 && i <= 22) g = 1;
      if (j >= 16 && j <= 18 && i >= 23 && i <= 28) g = 0.12; // the door
      if (j >= 22 && j <= 23 && i >= 8 && i <= 13) g = 0.5; // the chimney
      if (i >= 38) g = 0.35 + 0.18 * Math.sin(i * 1.9 + j * 0.35) + (Math.abs(j - 38) < 4 ? 0.3 * (0.5 + 0.5 * Math.sin(i * 2.4)) : 0); // the water
      row.push(Math.max(0, Math.min(1, g)));
    }
    A.push(row);
  }
  return A;
}
/** The perpendicular product tables of A, largest first: lists `left` (with the stretch in them) and `right` (of length 1), by turning pairs of columns until they are perpendicular. */
export function parts(A) {
  const m = A.length, n = A[0].length, U = Array.from({ length: n }, (_, j) => A.map((r) => r[j])), V = Array.from({ length: n }, (_, j) => Array.from({ length: n }, (_, k) => +(j === k)));
  const dot = (a, b) => a.reduce((s, x, i) => s + x * b[i], 0);
  for (let sweep = 0; sweep < 40; sweep++) {
    let off = 0;
    for (let p = 0; p < n; p++)
      for (let q = p + 1; q < n; q++) {
        const a = dot(U[p], U[p]), b = dot(U[q], U[q]), c = dot(U[p], U[q]);
        if (Math.abs(c) <= 1e-13 * Math.sqrt(a * b) || c === 0) continue;
        off = Math.max(off, Math.abs(c) / Math.sqrt(a * b));
        const z = (b - a) / (2 * c), t = Math.sign(z || 1) / (Math.abs(z) + Math.hypot(1, z)), k = 1 / Math.hypot(1, t), s = k * t;
        for (const [X, l] of [[U, m], [V, n]])
          for (let i = 0; i < l; i++) {
            const x = X[p][i], y = X[q][i];
            X[p][i] = k * x - s * y;
            X[q][i] = s * x + k * y;
          }
      }
    if (off < 1e-11) break;
  }
  return U.map((u, j) => ({ left: u, right: V[j], size: Math.sqrt(dot(u, u)) })).sort((a, b) => b.size - a.size);
}

/* A conversation: a block has rows and columns; saying a bit divides it. */
export const questions = {
  equal: { name: "The same?", size: 4, f: (x, y) => +(x === y) },
  even: { name: "Is the sum even?", size: 4, f: (x, y) => +((x + y) % 2 === 0) },
  less: { name: "Is mine larger?", size: 4, f: (x, y) => +(x < y) },
  common: { name: "Nothing in common?", size: 4, f: (x, y) => +((x & y) === 0) },
};
export const plain = (f, b) => new Set(b.rows.flatMap((x) => b.cols.map((y) => f(x, y)))).size === 1;
/** The fewest bits that settle the block, by trying everything. */
export function fewest(f, rows, cols, memo = new Map()) {
  const key = `${rows}|${cols}`;
  if (memo.has(key)) return memo.get(key);
  let best = plain(f, { rows, cols }) ? 0 : Infinity;
  if (best)
    for (const [list, side] of [[rows, 0], [cols, 1]])
      for (let k = 1; k < 1 << (list.length - 1); k++) {
        const a = list.filter((_, i) => (k >> i) & 1), b = list.filter((_, i) => !((k >> i) & 1));
        const c = 1 + Math.max(...[a, b].map((l) => (side ? fewest(f, rows, l, memo) : fewest(f, l, cols, memo))));
        if (c < best) best = c;
      }
  memo.set(key, best);
  return best;
}

/* Multiplications: a line is [p, q, r, s] and means (p a + q b)(r c + s d), in the order ac, ad, bc, bd. */
export const product = ([p, q, r, s]) => [p * r, p * s, q * r, q * s];
export const wanted = {
  complex: { name: "$i^2=-1$", results: [[1, 0, 0, -1], [0, 1, 1, 0]], says: ["$ac-bd$", "$ad+bc$"] },
  small: { name: "$\\varepsilon^2=0$", results: [[1, 0, 0, 0], [0, 1, 1, 0]], says: ["$ac$", "$ad+bc$"] },
};
/** The multiples with which the lists give `goal`, as fractions, or null. */
export function mix(lists, goal) {
  const n = lists.length, rows = goal.map((g, i) => [...lists.map((l) => frac(l[i])), frac(g)]);
  const lead = [];
  let r = 0;
  for (let c = 0; c < n && r < rows.length; c++) {
    const p = rows.findIndex((row, i) => i >= r && row[c][0]);
    if (p < 0) continue;
    [rows[r], rows[p]] = [rows[p], rows[r]];
    const d = rows[r][c];
    rows[r] = rows[r].map((x) => over(x, d));
    rows.forEach((row, i) => {
      if (i === r || !row[c][0]) return;
      const k = row[c];
      rows[i] = row.map((x, j) => minus(x, times(k, rows[r][j])));
    });
    lead.push(c);
    r++;
  }
  if (rows.slice(r).some((row) => row[n][0])) return null;
  const x = Array(n).fill(frac(0));
  lead.forEach((c, i) => (x[c] = rows[i][n]));
  return x;
}
