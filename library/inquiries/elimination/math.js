// The numbers behind the pieces of "One unknown less".
export const PRIMES = [2, 3, 5, 7, 11, 13];
export const seven = [21, 22, 60, 65, 77, 78, 90];
/** The exponents of the six primes. */
export const exponents = (n) => PRIMES.map((p) => { let c = 0; while (n % p === 0) (n /= p), c++; return c; });
export const together = (chosen) => chosen.map(exponents).reduce((a, b) => a.map((x, i) => x + b[i]), PRIMES.map(() => 0));

/** The equations of the second piece: numbers in front, then the right side. */
export const sheaves = [[1, 2, 1, 7], [1, 3, 3, 14], [2, 5, 5, 24]];
export const addRow = (t, from, to, m) => t.map((r, i) => (i === to ? r.map((x, j) => x + m * t[from][j]) : r));
export const finished = (t) => t.every((r, i) => r.slice(0, 3).every((x, j) => x === (i === j ? 1 : 0)));

/** Rain: the useful drops, each a set of packets as a number, and what is left of a new one. */
export const PACKETS = 8;
export const reduce = (kept, d) => { for (const k of [...kept].sort((a, b) => b - a)) if ((d ^ k) < d && Math.clz32(d) === Math.clz32(k)) d ^= k; return d; };
/** How many drops one film needs, with coins from `rnd`. */
export const film = (rnd, n = PACKETS) => { let kept = [], drops = 0; while (kept.length < n) { const r = reduce(kept, Math.floor(rnd() * 2 ** n)); drops++; if (r) kept.push(r); } return drops; };
export const square = (n) => { let p = 1; for (let i = 1; i <= n; i++) p *= 1 - 2 ** -i; return p; };
/** The average number of drops for a film of n packets. */
export const average = (n) => { let s = 0; for (let i = 1; i <= n; i++) s += 1 / (1 - 2 ** -i); return s; };

/** A net of three rows and three columns with one corner more. */
export const net = { at: [[90, 80], [260, 80], [430, 80], [90, 230], [260, 230], [430, 230], [90, 380], [260, 380], [430, 380]], lines: [[0, 1], [1, 2], [3, 4], [4, 5], [6, 7], [7, 8], [0, 3], [3, 6], [1, 4], [4, 7], [2, 5], [5, 8]] };
export const key = (a, b) => (a < b ? `${a}-${b}` : `${b}-${a}`);
/** Removes the points in this order and gives all new lines, and the lines still there. */
export const fill = (n, lines, order) => {
  let now = new Set(lines.map(([a, b]) => key(a, b)));
  const fresh = [], gone = new Set();
  for (const v of order) {
    const near = [];
    for (let i = 0; i < n; i++) if (i !== v && !gone.has(i) && now.has(key(i, v))) near.push(i);
    near.forEach((a, i) => near.slice(i + 1).forEach((b) => { if (!now.has(key(a, b))) now.add(key(a, b)), fresh.push([a, b]); }));
    gone.add(v);
  }
  return { fresh, gone };
};

/** Bounds y >= m x + c below, y <= m x + c above. */
export const below = [[-1, 1], [0.5, -1], [0, 0]];
export const above = [[1, 1], [-1, 5], [0, 3]];
export const FAR = 1000;
/** All x with l <= u for each pair, as an interval. */
export const shadow = (pairs) => {
  let [lo, hi] = [-FAR, FAR];
  for (const [l, u] of pairs) {
    const m = above[u][0] - below[l][0], c = above[u][1] - below[l][1];
    if (m > 0) lo = Math.max(lo, -c / m);
    else if (m < 0) hi = Math.min(hi, -c / m);
    else if (c < 0) hi = -FAR, lo = FAR;
  }
  return [lo, hi];
};
export const everyPair = [0, 1, 2].flatMap((l) => [0, 1, 2].map((u) => [l, u]));

/** Towns with roads: A is 0 and B is 5. */
export const towns = { names: ["A", "C", "D", "E", "F", "B"], at: [[60, 220], [210, 80], [210, 360], [370, 220], [500, 80], [640, 300]], roads: [[0, 1, 4], [0, 2, 2], [1, 2, 1], [1, 3, 5], [1, 4, 9], [2, 3, 8], [3, 4, 2], [3, 5, 7], [4, 5, 3], [2, 5, 15]] };
export const start = () => new Map(towns.roads.map(([a, b, d]) => [key(a, b), d]));
/** Leaves out the town k. Gives the new roads and the pairs that have changed. */
export const leave = (roads, k) => {
  const near = [...towns.names.keys()].filter((i) => i !== k && roads.has(key(i, k))), out = new Map(), changed = [];
  for (const [e, d] of roads) if (!e.split("-").includes(String(k))) out.set(e, d);
  near.forEach((a, i) => near.slice(i + 1).forEach((b) => {
    const d = roads.get(key(a, k)) + roads.get(key(k, b)), old = out.get(key(a, b));
    if (old === undefined || d < old) out.set(key(a, b), d), changed.push(key(a, b));
  }));
  return { roads: out, changed };
};

/** Rounds to so many digits that count. */
export const digits = (x, d) => (x === 0 ? 0 : Number(x.toPrecision(d)));
/** Solves e x + y = 1, x + y = 2 by removing x, with rounding after each step. */
export const machine = (e, d, second) => {
  const f = (x) => digits(x, d), [p, q] = second ? [[1, 1, 2], [e, 1, 1]] : [[e, 1, 1], [1, 1, 2]];
  const m = f(q[0] / p[0]), a = f(q[1] - f(m * p[1])), b = f(q[2] - f(m * p[2]));
  if (a === 0) return { m, a, b, x: NaN, y: NaN };
  const y = f(b / a);
  return { m, a, b, x: f(f(p[2] - f(p[1] * y)) / p[0]), y };
};
export const exact = (e) => ({ x: 1 / (1 - e), y: (1 - 2 * e) / (1 - e) });
