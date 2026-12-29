// The mathematics behind the pieces.
export const mod = (a, n) => ((a % n) + n) % n;
export const gcd = (a, b) => (b ? gcd(b, a % b) : Math.abs(a));

// ---- the eight movements of a tile, as shuffles of its eight triangles; triangle k lies between 45k and 45(k + 1) degrees
export const MOVES = [
  ["nothing", (k) => k], ["a quarter turn", (k) => mod(k + 2, 8)], ["a half turn", (k) => mod(k + 4, 8)], ["three quarters", (k) => mod(k + 6, 8)],
  ["over the upright axis", (k) => mod(3 - k, 8)], ["over the level axis", (k) => mod(-1 - k, 8)], ["over the rising diagonal", (k) => mod(1 - k, 8)], ["over the falling diagonal", (k) => mod(5 - k, 8)],
];
export const kept = (paint) => MOVES.map((_, i) => i).filter((i) => paint.every((c, k) => c === paint[MOVES[i][1](k)]));

// ---- the net of the six shuffles of three cards: 0, 1, 2 the turns, 3, 4, 5 the exchanges
export const S3 = [[0, 1, 2], [1, 2, 0], [2, 0, 1], [1, 0, 2], [2, 1, 0], [0, 2, 1]];
export const mul = (i, j) => S3.findIndex((p) => p.every((x, k) => x === S3[i][S3[j][k]]));
export const R = 1, F = 3; // the two colours

// ---- six cards and two moves; a move sends the card at place i to place move[i]
export const A = [1, 2, 3, 4, 0, 5], B = [5, 2, 1, 4, 3, 0];
export const all = (gens) => { // every element that can be reached, with a shortest word, the first move first
  const n = Object.values(gens)[0].length, start = [...Array(n).keys()], seen = new Map([[start.join(), { p: start, w: "" }]]);
  for (const { p, w } of seen.values()) for (const k in gens) {
    const q = p.map((x) => gens[k][x]);
    if (!seen.has(q.join())) seen.set(q.join(), { p: q, w: w + k });
  }
  return [...seen.values()];
};
export const GROUP = all({ a: A, b: B });
export const play = (cards, p) => { const out = []; cards.forEach((c, i) => (out[p[i]] = c)); return out; };
// The element that keeps the first i places and brings the card from place p to place i, or undefined.
export const stair = (i, p, G = GROUP) => G.find(({ p: g }) => g[p] === i && g.every((x, k) => k >= i || x === k));
export const heights = (n, G = GROUP) => [...Array(n).keys()].map((i) => [...Array(n).keys()].filter((p) => p >= i && stair(i, p, G)).length);

// ---- the grid
export const det = ([a, b], [c, d]) => a * d - b * c;
export const marked = (u, v, [x, y]) => {
  const D = det(u, v);
  if (D) return (x * v[1] - y * v[0]) % D === 0 && (u[0] * y - u[1] * x) % D === 0;
  const g = gcd(gcd(u[0], u[1]), gcd(v[0], v[1])), w = u[0] || u[1] ? u : v; // everything on one line
  if (!g) return !x && !y;
  const k = gcd(w[0], w[1]), e = [w[0] / k, w[1] / k], t = e[0] ? x / e[0] : y / e[1];
  const m = gcd(e[0] ? u[0] / e[0] : u[1] / e[1], e[0] ? v[0] / e[0] : v[1] / e[1]);
  return e[0] * y === e[1] * x && Number.isInteger(t) && t % m === 0;
};

// ---- lines on the board with p times p points
export const lineOf = (p, [x, y]) => [...Array(p).keys()].map((k) => [(k * x) % p, (k * y) % p]);
// how many points lie on none of the lines; the origin is on every line, but on none if there is no line
export const bare = (p, on) => p * p - new Set(on.flatMap((q) => lineOf(p, q).map(String))).size;

// ---- sums on a clock
export const sums = (n, A) => [...new Set(A.flatMap((a) => A.map((b) => (a + b) % n)))].sort((a, b) => a - b);

// ---- steps of 1 and of alpha, at most N of each, between 0 and 2
export const reach = (alpha, N) => {
  const out = [];
  for (let k = -N; k <= N; k++) for (let m = -N; m <= N; m++) { const x = m + k * alpha; if (x > -1e-9 && x < 2 + 1e-9) out.push(x); }
  return out.sort((a, b) => a - b).filter((x, i, l) => !i || x - l[i - 1] > 1e-9);
};
