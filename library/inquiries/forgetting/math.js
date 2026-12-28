// The mathematics of the pieces, without a page.
export const range = (n) => Array.from({ length: n }, (_, i) => i);
export const gcd = (a, b) => (b ? gcd(b, a % b) : a);
export const lcm = (a, b) => (a * b) / gcd(a, b);

// plans: before[j] lists the jobs directly before j; a state is a set of jobs as a number
export const plans = {
  bent: { name: "First plan", before: [[], [], [0, 1], [1]], at: [[-55, 55], [55, 55], [-55, -55], [55, -55]] },
  row: { name: "In a row", before: [[], [0], [1], [2]], at: [[0, 78], [0, 26], [0, -26], [0, -78]] },
  base: { name: "Second plan", before: [[], [0], [0], []], at: [[-30, 55], [-75, -55], [15, -55], [80, 0]] },
  free: { name: "All free", before: [[], [], [], []], at: [[-81, 0], [-27, 0], [27, 0], [81, 0]] },
};
export const has = (s, j) => (s >> j) & 1;
export const size = (s) => (s ? (s & 1) + size(s >> 1) : 0);
export const states = (before) => range(2 ** before.length).filter((s) => before.every((b, j) => !has(s, j) || b.every((i) => has(s, i))));
/** The pairs of states with one job of difference. */
export const covers = (S) => S.flatMap((s) => S.filter((t) => (s & t) === s && size(t) === size(s) + 1).map((t) => [s, t]));

// mazes with m rows of n rooms; a wall stands between two rooms and joins two posts
export const places = (m, n) => {
  const out = [], post = (r, c) => (r === 0 || c === 0 || r === m || c === n ? "out" : `${r},${c}`);
  for (let r = 0; r < m; r++) for (let c = 0; c < n; c++) {
    if (c < n - 1) out.push({ rooms: [r * n + c, r * n + c + 1], posts: [post(r, c + 1), post(r + 1, c + 1)], line: [c + 1, r, c + 1, r + 1] });
    if (r < m - 1) out.push({ rooms: [r * n + c, (r + 1) * n + c], posts: [post(r + 1, c), post(r + 1, c + 1)], line: [c, r + 1, c + 1, r + 1] });
  }
  return out;
};
export const posts = (m, n) => ["out", ...range(m - 1).flatMap((r) => range(n - 1).map((c) => `${r + 1},${c + 1}`))];
/** The parts of a net: for each point the name of its part, and whether there is a ring. */
export const parts = (points, lines) => {
  const up = Object.fromEntries(points.map((p) => [p, p])), root = (p) => (String(up[p]) === String(p) ? p : root(up[p]));
  let ring = false;
  for (const [a, b] of lines) String(root(a)) === String(root(b)) ? (ring = true) : (up[root(a)] = root(b));
  return { of: Object.fromEntries(points.map((p) => [p, root(p)])), count: points.filter((p) => String(root(p)) === String(p)).length, ring };
};
export const maze = (m, n, walls) => {
  const P = places(m, n);
  return { rooms: parts(range(m * n), P.filter((_, i) => !walls[i]).map((p) => p.rooms)), posts: parts(posts(m, n), P.filter((_, i) => walls[i]).map((p) => p.posts)) };
};

// the baker: portions of dough for a loaf, spoons for a portion
export const recipe = [[3, 1], [1, 4]], dough = [[5, 3], [4, 5]];
export const forward = (order) => { const d = range(2).map((j) => order[0] * recipe[0][j] + order[1] * recipe[1][j]); return [order, d, range(2).map((k) => d[0] * dough[0][k] + d[1] * dough[1][k])]; };
export const backward = (price) => { const d = range(2).map((j) => dough[j][0] * price[0] + dough[j][1] * price[1]); return [range(2).map((i) => recipe[i][0] * d[0] + recipe[i][1] * d[1]), d, price]; };

// a calculation in steps, and its slopes from the end
export const steps = [["a", "+", "x", "y"], ["b", "*", "y", "z"], ["c", "*", "a", "b"], ["R", "+", "c", "a"]];
const doing = { "+": (a, b) => a + b, "-": (a, b) => a - b, "*": (a, b) => a * b };
export const values = (input, S = steps) => S.reduce((v, [c, o, a, b]) => ({ ...v, [c]: doing[o](v[a], v[b]) }), input);
/** The prices after k steps back. */
export const prices = (v, k, S = steps) => {
  const p = Object.fromEntries(Object.keys(v).map((n) => [n, 0]));
  p[S.at(-1)[0]] = 1;
  for (const [c, o, a, b] of [...S].reverse().slice(0, k)) {
    const q = p[c];
    p[a] += o === "*" ? q * v[b] : q;
    p[b] += o === "*" ? q * v[a] : o === "-" ? -q : q;
  }
  return p;
};

export const divisors = (n) => range(n).map((i) => i + 1).filter((d) => n % d === 0);

// subgroups of pairs of remainders modulo m and n; a subgroup is a sorted list of numbers x n + y
export const span = (m, n, gens) => {
  const H = new Set([0]), todo = [0];
  for (const h of todo) for (const g of gens) { const k = ((Math.floor(h / n) + Math.floor(g / n)) % m) * n + ((h + g - n * (Math.floor(h / n) + Math.floor(g / n))) % n); if (!H.has(k)) H.add(k), todo.push(k); }
  return [...H].sort((a, b) => a - b);
};
export const silent = (m, n, note, x) => (Math.floor(note / n) * Math.floor(x / n) * n + (note % n) * (x % n) * m) % (m * n) === 0;
export const partner = (m, n, H) => range(m * n).filter((u) => H.every((x) => silent(m, n, u, x)));
export const subgroups = (m, n) => [...new Set(range(m * n).flatMap((a) => range(m * n).map((b) => span(m, n, [a, b]).join())))].map((s) => s.split(",").map(Number));
