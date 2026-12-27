// The mathematics of the pieces, without a page.
export const range = (n) => Array.from({ length: n }, (_, i) => i);
export const dot = (x, y) => x.reduce((s, a, i) => s + a * y[i], 0);
export const minus = (x, y) => x.map((a, i) => a - y[i]);
export const plus = (x, y, t = 1) => x.map((a, i) => a + t * y[i]);

// the hill: ways from a place to a place with the measured difference; S has the height 0
export const ways = [["S", "A", 33], ["A", "B", 25], ["S", "B", 51], ["B", "C", -15], ["C", "S", -41]];
export const mistakes = (h) => ways.map(([a, b, m]) => m - ((h[b] ?? 0) - (h[a] ?? 0)));
export const squares = (x) => dot(x, x);

// eight amperes from S to A: p of them over B, and q of these over C
export const currents = (p, q) => [["S", "A", 8 - p], ["B", "A", p], ["S", "B", p - q], ["C", "B", q], ["S", "C", q]];

/** Subtract the shadow on the first arrow, then on the next, and so on; perpendicular arrows for the same space. */
export const upright = (us) => us.reduce((L, u) => { const w = L.reduce((v, e) => plus(v, e, -dot(u, e) / dot(e, e)), u); return dot(w, w) > 1e-12 ? [...L, w] : L; }, []);
export const nearest = (x, us) => upright(us).reduce((p, e) => plus(p, e, dot(x, e) / dot(e, e)), x.map(() => 0));

// the picture in the box, and rays through it
export const size = 8;
export const hidden = ["00111100", "01000010", "10100101", "10000001", "10100101", "10011001", "01000010", "00111100"].flatMap((r) => [...r].map(Number));
export const directions = [[1, 0], [0, 1], [1, 1], [1, -1], [1, 2], [2, 1], [1, -2], [2, -1]];
export const rays = ([dx, dy], n = size) => {
  const L = new Map();
  for (const i of range(n * n)) { const k = dy * (i % n) - dx * Math.floor(i / n); L.set(k, [...(L.get(k) ?? []), i]); }
  return [...L.values()];
};
export const sum = (x, ray) => ray.reduce((s, i) => s + x[i], 0);
/** Put all rays of one direction right; they have no square in common. */
export const correct = (x, d, goal = hidden, n = size) => { const y = [...x]; for (const r of rays(d, n)) { const c = (sum(goal, r) - sum(x, r)) / r.length; for (const i of r) y[i] += c; } return y; };
export const worst = (x, ds, goal = hidden, n = size) => Math.max(...ds.flatMap((d) => rays(d, n).map((r) => Math.abs(sum(goal, r) - sum(x, r)))));

// a missing power on the interval from 0 to 1
export const distance = (m, ns) => ns.reduce((d, n) => (d * Math.abs(m - n)) / (m + n + 1), 1 / Math.sqrt(2 * m + 1));
/** The numbers before the powers in the nearest combination. */
export const numbers = (m, ns) => {
  const c = ns.reduce((d, n) => (d * (m - n)) / (m + n + 1), 1);
  return ns.map((a) => (-c * ns.reduce((t, n) => t * (-a - 1 - n), 1)) / ((m - a) * ns.reduce((t, n) => (n === a ? t : t * (n - a)), 1)));
};

// other distances: how far is 0 from the line of all y with a . y = b, and which points of it are nearest
export const touch = {
  circle: { name: "Circle", far: (a, b) => Math.abs(b) / Math.hypot(...a), at: (a, b) => [a.map((t) => (t * b) / dot(a, a))] },
  corner: { name: "Square on a corner", far: (a, b) => Math.abs(b) / Math.max(Math.abs(a[0]), Math.abs(a[1])), at: (a, b) => { const [s, t] = a.map(Math.abs), P = [[b / a[0], 0], [0, b / a[1]]]; return Math.abs(s - t) < 1e-9 ? P : [s > t ? P[0] : P[1]]; } },
  side: { name: "Square on a side", far: (a, b) => Math.abs(b) / (Math.abs(a[0]) + Math.abs(a[1])), at: (a, b) => { const r = Math.abs(b) / (Math.abs(a[0]) + Math.abs(a[1])), g = Math.sign(b), sign = a.map((t) => (Math.abs(t) < 1e-9 ? [-1, 1] : [Math.sign(t) * g])); return sign[0].flatMap((u) => sign[1].map((v) => [u * r, v * r])); } },
};

// a grid with short and with long arrows
export const short = [[60, 18], [-14, 56]];
export const long = [plus(plus(short[0], short[0]), short[1]), plus(plus(plus(short[0], short[0]), short[0]), plus(short[1], short[1]))];
export const share = (x, [u, v]) => { const D = u[0] * v[1] - u[1] * v[0]; return [(x[0] * v[1] - x[1] * v[0]) / D, (u[0] * x[1] - u[1] * x[0]) / D]; };
export const mix = ([s, t], [u, v]) => [s * u[0] + t * v[0], s * u[1] + t * v[1]];
export const rounded = (x, B) => mix(share(x, B).map(Math.round), B);
export const best = (x) => { const c = share(x, short).map(Math.round); return range(25).map((k) => mix([c[0] + (k % 5) - 2, c[1] + Math.floor(k / 5) - 2], short)).sort((p, q) => squares(minus(p, x)) - squares(minus(q, x)))[0]; };
