// The mathematics of the pieces, without a page.

/** Two tables of walking times, as lists of [place, place, hours], for the places 0 to 3. */
export const tables = {
  plain: [[0, 1, 4], [1, 2, 3], [2, 3, 4], [0, 3, 3], [0, 2, 5], [1, 3, 5]],
  valleys: [[0, 1, 3], [0, 2, 3], [0, 3, 3], [1, 2, 6], [1, 3, 6], [2, 3, 6]],
};

/** Five places on streets: two rows of a table are compared. */
export const town = [
  [0, 2, 5, 6, 3],
  [2, 0, 3, 6, 5],
  [5, 3, 0, 4, 6],
  [6, 6, 4, 0, 3],
  [3, 5, 6, 3, 0],
];
export const gaps = (d, x, y) => d.map((_, p) => Math.abs(d[x][p] - d[y][p]));

/** Five copies of one text: in how many places two of them differ. */
export const copies = [
  [0, 5, 5, 9, 11],
  [5, 0, 6, 10, 12],
  [5, 6, 0, 6, 8],
  [9, 10, 6, 0, 6],
  [11, 12, 8, 6, 0],
];
/** How far the ways from o to x and to y run together. */
export const together = (d, o, x, y) => (d[o][x] + d[o][y] - d[x][y]) / 2;
export const isDistance = (d) => d.every((r, x) => r.every((v, y) => v === d[y][x] && (x === y ? v === 0 : v > 0) && d.every((_, z) => v <= d[x][z] + d[z][y] + 1e-12)));
/** The three sums of four places. */
export const sums = (d, a, b, c, e) => [d[a][b] + d[c][e], d[a][c] + d[b][e], d[a][e] + d[b][c]];
export const isTree = (d) => {
  const n = d.length;
  for (let a = 0; a < n; a++) for (let b = 0; b < n; b++) for (let c = 0; c < n; c++) for (let e = 0; e < n; e++) {
    const [, s, t] = sums(d, a, b, c, e).sort((p, q) => p - q);
    if (Math.abs(s - t) > 1e-9) return false;
  }
  return true;
};
/** Who is still together at the height t on the ways from o. */
export const bundles = (d, o, t) => {
  const out = [];
  for (let x = 0; x < d.length; x++) if (x !== o && d[o][x] >= t) (out.find((g) => together(d, o, g[0], x) >= t) ?? (out.push([]), out.at(-1))).push(x);
  return out;
};
/** The branches from o, in an order in which neighbours stay together longest, with their columns. */
export const drawing = (d, o) => {
  const put = (xs, t) => {
    if (xs.length < 2) return xs;
    const at = Math.min(...xs.flatMap((x) => xs.filter((y) => y !== x).map((y) => together(d, o, x, y))));
    const left = [...xs], parts = [];
    while (left.length) {
      const f = left.shift(), g = [f];
      for (let i = left.length - 1; i >= 0; i--) if (together(d, o, f, left[i]) > at + 1e-9) g.push(left.splice(i, 1)[0]);
      parts.push(g.sort((a, b) => a - b));
    }
    return parts.flatMap((p) => put(p, at));
  };
  return put(d.map((_, i) => i).filter((i) => i !== o), 0);
};

/** Four points in the plane: squares of the sides, of the diagonals, and what is left. */
export const square = ([ax, ay], [bx, by]) => (ax - bx) ** 2 + (ay - by) ** 2;
export const diagonals = (p) => ({
  sides: [0, 1, 2, 3].map((i) => square(p[i], p[(i + 1) % 4])),
  across: [square(p[0], p[2]), square(p[1], p[3])],
  rest: (p[0][0] - p[1][0] + p[2][0] - p[3][0]) ** 2 + (p[0][1] - p[1][1] + p[2][1] - p[3][1]) ** 2,
});

/** Random corners of a cube, and in how many places any two of them differ. */
export const random = (seed) => () => {
  seed = (seed + 0x6d2b79f5) | 0;
  let t = Math.imul(seed ^ (seed >>> 15), 1 | seed);
  t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
  return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
};
export const crowd = (n, k, rnd) => {
  const who = Array.from({ length: k }, () => Uint8Array.from({ length: n }, () => (rnd() < 0.5 ? 0 : 1))), out = [];
  for (let i = 0; i < k; i++) for (let j = 0; j < i; j++) {
    let c = 0;
    for (let m = 0; m < n; m++) c += who[i][m] ^ who[j][m];
    out.push(c);
  }
  return out;
};

/** Somebody new among three places: which of the two demands fails, and for which pair. */
export const three = [[0, 5, 6], [5, 0, 4], [6, 4, 0]];
export const newcomer = (d, f) => {
  for (let x = 0; x < f.length; x++) for (let y = 0; y < x; y++) {
    if (f[x] + f[y] < d[x][y]) return [y, x, "short"];
    if (Math.abs(f[x] - f[y]) > d[x][y]) return f[x] > f[y] ? [y, x, "far"] : [x, y, "far"];
  }
  return null;
};
/** The distances of somebody new from a few places, carried on to all others. */
export const carry = (d, f) => d.map((_, y) => Math.min(...Object.keys(f).map((a) => f[a] + d[a][y])));

/** The house of all whole numbers: 1 if the digit number m of the larger one is 1, in binary, and 2 if not. */
export const house = (m, n) => (m === n ? 0 : m > n ? house(n, m) : Math.floor(n / 2 ** m) % 2 ? 1 : 2);
/** The smallest number beyond the places 0 to k−1 with the wished distances to them. */
export const resident = (wish) => 2 ** wish.length + wish.reduce((s, w, m) => s + (w === 1 ? 2 ** m : 0), 0);

/** Can a table be put into a flat space? The formula with squares, tested by elimination. */
export const flat = (d) => {
  const n = d.length - 1, g = Array.from({ length: n }, (_, i) => Array.from({ length: n }, (_, j) => (d[0][i + 1] ** 2 + d[0][j + 1] ** 2 - d[i + 1][j + 1] ** 2) / 2));
  for (let k = 0; k < n; k++) {
    if (g[k][k] < -1e-9) return false;
    if (g[k][k] < 1e-9) {
      if (g[k].slice(k).some((v) => Math.abs(v) > 1e-7)) return false;
      continue;
    }
    for (let i = k + 1; i < n; i++) for (let j = n - 1; j >= k; j--) g[i][j] -= (g[i][k] * g[k][j]) / g[k][k];
  }
  return true;
};
