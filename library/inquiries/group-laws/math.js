// The mathematics behind the pieces.
export const mod = (a, n) => ((a % n) + n) % n;
const lines = (s) => s.split(" ").map((r) => [...r].map((x) => (x === "." ? -1 : "ABCDEF".indexOf(x))));

// ---- the torn table: the six shuffles of three cards, rows, columns and names mixed
export const FULL = lines("ACDBFE CBFAED EFBDCA FDCEAB BAECDF DEAFBC");
export const TORN = lines("AC...E ..FA.D EF...A .D.... ..E.DF D..F.C");
// The letter of the empty field (r, c) by the rule of the corners, with the two rectangles that show it. The first field of each is the corner opposite.
export const corner = (G, r, c) => {
  const n = G.length, at = [...Array(n).keys()];
  for (const r1 of at) for (const c1 of at) {
    if (r1 === r || c1 === c || G[r1][c1] < 0 || G[r1][c] < 0 || G[r][c1] < 0) continue;
    for (const u of at) for (const v of at) {
      if ((u === r && v === c) || G[u][v] < 0) continue;
      for (const u1 of at) for (const v1 of at)
        if (u1 !== u && v1 !== v && G[u1][v1] === G[r1][c1] && G[u1][v] === G[r1][c] && G[u][v1] === G[r][c1]) return { letter: G[u][v], ours: [[r1, c1], [r1, c], [r, c1], [r, c]], other: [[u1, v1], [u1, v], [u, v1], [u, v]] };
    }
  }
  return null;
};
// The letters that do not yet stand in the row or the column.
export const free = (G, r, c) => [...Array(G.length).keys()].filter((x) => !G[r].includes(x) && !G.some((row) => row[c] === x));
// The letter that finds no other place in the row or in the column of the empty field (r, c), and which of the two it is.
export const only = (G, r, c) => {
  const at = [...Array(G.length).keys()];
  for (const x of free(G, r, c)) {
    if (!at.some((v) => v !== c && G[r][v] < 0 && free(G, r, v).includes(x))) return [x, "row"];
    if (!at.some((u) => u !== r && G[u][c] < 0 && free(G, u, c).includes(x))) return [x, "column"];
  }
  return null;
};
// What can be filled in with both rules, or with the lines alone.
export const solve = (G0, corners = true) => {
  const G = G0.map((r) => [...r]);
  for (let on = true; on; ) {
    on = false;
    G.forEach((row, r) => row.forEach((x, c) => {
      if (x >= 0) return;
      const f = free(G, r, c), y = f.length === 1 ? f[0] : (only(G, r, c)?.[0] ?? (corners ? corner(G, r, c)?.letter : undefined));
      if (y !== undefined) (G[r][c] = y), (on = true);
    }));
  }
  return G;
};

// ---- a square whose field (r0, c0) becomes the place of 1
export const FIVE = lines("ABCDE BADEC CEABD DCEAB EDBCA");
// product[x][y] is the letter in the row called x and the column called y
export const named = (S, r0, c0) => {
  const n = S.length, P = S.map(() => Array(n));
  for (let r = 0; r < n; r++) for (let c = 0; c < n; c++) P[S[r][c0]][S[r0][c]] = S[r][c];
  return P;
};
export const wrong = (P) => {
  const out = [], at = P.keys();
  for (const x of at) for (let y = 0; y < P.length; y++) for (let z = 0; z < P.length; z++) if (P[P[x][y]][z] !== P[x][P[y][z]]) out.push([x, y, z]);
  return out;
};

// ---- the test in the middle
const clock = [0, 1, 2, 3, 4, 5], order = [0, 4, 3, 1, 5, 2]; // names of the hours, mixed
const one = clock.map((x) => clock.map((y) => order[(order.indexOf(x) + order.indexOf(y)) % 6]));
export const TABLES = {
  first: "012345 103254 234501 325410 450132 541023".split(" ").map((r) => [...r].map(Number)),
  second: one,
  third: one.map((r, x) => r.map((v, y) => (x === 2 && y === 5 ? (v + 1) % 6 : v))),
};
export const middle = (P, a) => {
  let bad = null, n = 0;
  P.forEach((_, x) => P.forEach((_, y) => P[P[x][a]][y] !== P[x][P[a][y]] && (n++, (bad ??= [x, y]))));
  return { n, bad };
};
// All products of the given elements.
export const closed = (P, list) => {
  const s = new Set(list);
  for (let k = -1; k !== s.size; ) {
    k = s.size;
    for (const a of [...s]) for (const b of [...s]) s.add(P[a][b]);
  }
  return s;
};

// ---- words; a letter is 1 or 2, its inverse -1 or -2; the word is read from the right
export const add = (w, s) => (w.length && w[0] === -s ? w.slice(1) : [s, ...w]);
export const shuffles = (w) => {
  const n = w.length, out = {};
  for (const l of [1, 2]) {
    const f = Array(n + 1).fill(-1), asked = Array(n + 1).fill(false);
    [...w].reverse().forEach((s, i) => (s === l ? ((f[i] = i + 1), (asked[i] = true)) : s === -l && ((f[i + 1] = i), (asked[i + 1] = true))));
    const left = [...f.keys()].filter((x) => !f.includes(x));
    f.forEach((y, x) => y < 0 && (f[x] = left.includes(x) ? left.splice(left.indexOf(x), 1)[0] : left.shift()));
    out[l] = { f, asked };
  }
  return out;
};
export const apply = (w, x) => {
  const s = shuffles(w), path = [x];
  for (const l of [...w].reverse()) path.push(l > 0 ? s[l].f[path.at(-1)] : s[-l].f.indexOf(path.at(-1)));
  return path;
};

// ---- doubling on a clock with p hours, p an odd prime
export const doubling = (p) => {
  const out = [1];
  for (let x = 2 % p; x !== 1; x = (2 * x) % p) out.push(x);
  return out;
};
export const primes = (n) => {
  const out = [];
  for (let q = 2; n > 1; q++) if (n % q === 0) for (out.push(q); n % q === 0; ) n /= q;
  return out;
};
export const ODD = [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47];

// ---- two tiles in four fields 0 1 / 2 3
export const side = (i, j) => i !== j && (i ^ j) !== 3;

// ---- the net of the ten pairs of five letters
export const PAIRS = [0, 1, 2, 3, 4].flatMap((i) => [0, 1, 2, 3, 4].filter((j) => j > i).map((j) => [i, j]));
export const joined = (a, b) => !a.some((x) => b.includes(x));
export const moved = (t, pair) => pair.map((x) => t[x]).sort((a, b) => a - b);
