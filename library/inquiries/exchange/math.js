// The mathematics of the pieces, without any drawing, so that check.mjs can test it.

/** The urn. `rule(k)` is the step at which the ball k is taken out, or Infinity. */
export const rules = {
  low: { name: "The lowest", out: (k) => k },
  high: { name: "The highest", out: (k) => (k % 10 ? Infinity : k / 10) },
  seven: { name: "The lowest above $7$", out: (k) => (k > 7 ? k - 7 : Infinity) },
};
export const comes = (k) => Math.ceil(k / 10);
export const inUrn = (rule, k, n) => comes(k) <= n && rules[rule].out(k) > n;

/** 1024 players, as on average, after at most n rounds. */
export const evening = (n, all = 1024) => {
  const losers = all / 2 ** n, each = 2 ** n - 1;
  return { losers, winners: all - losers, each, won: all - losers, lost: losers * each };
};

export const contrast = (x, n = 1) => {
  for (let i = 0; i < n; i++) x = (x * x) / (x * x + (1 - x) * (1 - x));
  return x;
};
/** The grey that is 1/4 after n presses. */
export const late = (n) => 1 / (1 + 3 ** (1 / 2 ** n));

/** The lake with 2^j lighthouses: its diameter, and the places of the lamps, with the reader at the origin and the centre above. */
export const lake = (j) => 2 ** (j + 1) / Math.PI;
export const lamps = (j) => {
  const D = lake(j), N = 2 ** j;
  return Array.from({ length: N }, (_, i) => {
    const t = ((2 * i + 1) * Math.PI) / N; // the angle at the centre, from the reader
    return [(D / 2) * Math.sin(t), (D / 2) * (1 - Math.cos(t))];
  });
};
export const light = (list) => list.reduce((s, [x, y]) => s + 1 / (x * x + y * y), 0);
/** Where the line through C and the lamp P meets the larger lake. */
export const twoLamps = (j, [x, y]) => {
  const R = lake(j), cx = 0, cy = R;
  let [u, v] = [x - cx, y - cy];
  const d = Math.hypot(u, v);
  [u, v] = d < 1e-9 * R ? [1, 0] : [u / d, v / d];
  return [[cx + R * u, cy + R * v], [cx - R * u, cy - R * v]];
};

/** The root of m: the smallest r with m = r^j. */
export const root = (m) => {
  for (let r = 2; r * r <= m; r++) for (let q = r * r; q <= m; q *= r) if (q === m) return root(r);
  return m;
};
/** The pieces 1/m^k of the stick, in groups: [name, length of the group, [[m, k, length] ...] down to a least length]. */
export const stick = (by, least = 0.0006) => {
  const M = 400, groups = new Map(), put = (g, p) => groups.set(g, [...(groups.get(g) ?? []), p]);
  for (let m = 2; m <= M; m++) for (let k = 2; k === 2 || m ** -k >= least; k++) if (m ** -k >= least) put(by === "m" ? m : by === "k" ? k : root(m), [m, k, m ** -k]);
  const total = (g) => {
    if (by === "m") return 1 / (g * (g - 1));
    let s = 0;
    if (by === "k") {
      const T = 3000;
      for (let m = 2; m <= T; m++) s += m ** -g;
      return s + (T + 0.5) ** (1 - g) / (g - 1);
    }
    for (let i = 2; g ** i < 1e17; i++) s += 1 / (g ** i - 1);
    return s;
  };
  return [...groups].sort((a, b) => a[0] - b[0]).map(([g, list]) => [g, total(g), list.sort((a, b) => b[2] - a[2])]);
};

/** The loaf with a bad corner: its height, and its volume over the rectangle from (a, b) to (1, 1). */
export const loaf = (x, y) => (x * x - y * y) / (x * x + y * y) ** 2;
export const theta = (x, y) => Math.atan2(y, x);
export const rest = (a, b) => theta(a, 1) + theta(1, b) - theta(1, 1) - theta(a, b);

/** The crowd of N arrows: the chances of m = -1, -1 + 2/N, ..., 1. */
const logs = [0];
const lf = (n) => {
  for (let i = logs.length; i <= n; i++) logs.push(logs[i - 1] + Math.log(i));
  return logs[n];
};
export const chances = (N, J, h) => {
  const w = [];
  for (let i = 0; i <= N; i++) {
    const m = (2 * i) / N - 1;
    w.push(lf(N) - lf(i) - lf(N - i) + N * ((J / 2) * m * m + h * m));
  }
  const top = Math.max(...w), e = w.map((v) => Math.exp(v - top)), all = e.reduce((s, v) => s + v, 0);
  return e.map((v) => v / all);
};
export const mean = (N, J, h) => chances(N, J, h).reduce((s, p, i) => s + p * ((2 * i) / N - 1), 0);
