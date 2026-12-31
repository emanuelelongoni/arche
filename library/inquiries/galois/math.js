// The mathematics behind the pieces of "Look-alikes". No drawing here, so that check.mjs can test it.
const range = (n) => Array.from({ length: n }, (_, i) => i);
export const mod = (a, n) => ((a % n) + n) % n;
export const many = (n, one, more = `${one}s`) => `${n} ${n === 1 ? one : more}`;
const listed = (l) => (l.length < 2 ? `${l[0]}` : `${l.slice(0, -1).join(", ")} and ${l.at(-1)}`);

/* Five lamps. */
export const lamps = [2, 2, 5, 7, 5];
export const product = (p, factors) => p.map((x) => factors.reduce((s, a) => s * (x - a), 1) + 0);
export function saysLamps(p, factors) {
  if (!factors.length) return "No factor is on. The empty product is 1 everywhere.";
  const q = product(p, factors), on = q.filter((x) => x).length;
  return !on ? "The product is 0 on all lamps." : on === 1 ? `Only one lamp is not 0. Dividing by ${`${q.find((x) => x)}`.replace("-", "−")} makes it 1.` : `${on} lamps are not 0.`;
}

/* Twelve notes: a chord is a list of 12 zeros and ones. */
export const shifted = (p, k) => p.map((_, i) => p[mod(i - k, p.length)]);
export const period = (p) => range(p.length).map((i) => i + 1).find((d) => shifted(p, d).every((x, i) => x === p[i]));
export function saysChord(p, k) {
  const q = shifted(p, k), both = range(12).filter((i) => p[i] && q[i]);
  return both.length ? `In common: ${both.length === 1 ? `only the note ${both[0]}` : `the notes ${listed(both)}`}.` : "The two have nothing in common. The product is silence.";
}

/* Numbers a + b√2 + c√5 + d√10 and their four values. */
export const signs = [[1, 1], [1, -1], [-1, 1], [-1, -1]];
export const fourValues = ([a, b, c, d]) => signs.map(([s, t]) => a + b * s * Math.SQRT2 + c * t * Math.sqrt(5) + d * s * t * Math.sqrt(10));
/** Equal values get equal numbers 0, 1, 2, … in the order in which they come. */
export const classes = (v, near = (x, y) => Math.abs(x - y) < 1e-7) => { const seen = []; return v.map((x) => { let i = seen.findIndex((y) => near(x, y)); if (i < 0) i = seen.push(x) - 1; return i; }); };
export const sizes = (c) => range(Math.max(...c) + 1).map((k) => c.filter((x) => x === k).length);
export const saysFour = (v) => { const n = sizes(classes(v)).length; return n === 1 ? "All four corners show the same number." : n === 4 ? "Four different numbers." : `Two different numbers, each at two corners.`; };

/* Groups as lists of permutations. Their elements are the places. */
const after = (p, q) => q.map((i) => p[i]);
const turn = (r, k) => range(k).reduce((p) => after(p, r), r.map((_, i) => i));
/** The elements r^i, and r^i s if there is an s. */
const group = (name, r, order, s) => {
  const all = (s ? [0, 1] : [0]).flatMap((j) => range(order).map((i) => [j ? after(turn(r, i), s) : turn(r, i), `${i ? `r${i > 1 ? `^${i}` : ""}` : j ? "" : "1"}${j ? "s" : ""}`]));
  return { name, names: all.map(([, w]) => w), times: all.map(([p]) => all.map(([q]) => all.findIndex(([x]) => `${x}` === `${after(p, q)}`))) };
};
export const groups = [
  group("Turns of a hexagon", [1, 2, 3, 4, 5, 0], 6),
  group("Triangle", [1, 2, 0], 3, [0, 2, 1]),
  group("Rectangle", [1, 0, 3, 2], 2, [2, 3, 0, 1]),
  group("Square", [1, 2, 3, 0], 4, [0, 3, 2, 1]),
];
/** The smallest partition respected from the left, or from both sides, in which the given pairs are alike: a class number for each place. */
export function spread(g, pairs, both = false) {
  const n = g.names.length, c = range(n);
  const join = (a, b) => { const [u, v] = [c[a], c[b]].sort((x, y) => x - y); if (u === v) return; range(n).forEach((i) => c[i] === v && (c[i] = u)); };
  for (const [a, b] of pairs) for (const r of range(n)) for (const u of both ? range(n) : [0]) join(g.times[g.times[r][a]][u], g.times[g.times[r][b]][u]);
  return classes(c, (x, y) => x === y);
}
export const saysSpread = (c) => { const s = sizes(c); return s.length === c.length ? "All places are different." : s.length === 1 ? "All places look alike." : `${s.length} classes with ${s[0]} places each.`; };

/* Six values of a∛2 + bω∛2 + cω. */
const cis = (k) => [Math.cos((2 * Math.PI * k) / 3), Math.sin((2 * Math.PI * k) / 3)], c2 = Math.cbrt(2);
export const sixValues = ([a, b, c]) => [1, 2].flatMap((e) => range(3).map((k) => { const p = cis(k), q = cis(k + e), w = cis(e); return [0, 1].map((i) => a * c2 * p[i] + b * c2 * q[i] + c * w[i]); }));
export const close = (p, q) => Math.hypot(p[0] - q[0], p[1] - q[1]) < 1e-6;
export const saysSix = (v) => { const s = sizes(classes(v, close)); return s.length === 1 ? "One value, six times." : `${s.length} different values, ${s[0] === 1 ? "each once" : `each ${["", "", "twice", "three times"][s[0]]}`}.`; };

/* Equations and their complex roots. Coefficients from the constant one up. */
export const equations = [
  { f: [1, -3, -2, 2, 1], name: "x^4 + 2x^3 - 2x^2 - 3x + 1" },
  { f: [9, 0, -14, 0, 1], name: "x^4 - 14x^2 + 9" },
  { f: [-12, 8, 0, 0, 1], name: "x^4 + 8x - 12" },
  { f: [-2, 0, 0, 0, 0, 0, 1], name: "x^6 - 2" },
];
const mul = ([a, b], [c, d]) => [a * c - b * d, a * d + b * c], div = (x, [c, d]) => { const n = c * c + d * d; return mul(x, [c / n, -d / n]); };
export const at = (f, z) => f.reduceRight((s, c) => { const m = mul(s, z); return [m[0] + c, m[1]]; }, [0, 0]);
export function roots(f) {
  let z = range(f.length - 1).map((k) => [2 * Math.cos(2.3 * k + 0.4), 2 * Math.sin(2.3 * k + 0.4)]);
  for (const _ of range(400)) z = z.map((x, i) => { const d = z.reduce((s, y, j) => (i === j ? s : mul(s, [x[0] - y[0], x[1] - y[1]])), [1, 0]), q = div(at(f, x), d); return [x[0] - q[0], x[1] - q[1]]; });
  return z;
}
/** The classes of the roots of f under x^n + wx. */
export const grouped = (f, n, w) => { const h = range(n + 1).map((i) => +(i === n) + (i === 1 ? w : 0)); return classes(roots(f).map((z) => at(h, z)), (p, q) => Math.hypot(p[0] - q[0], p[1] - q[1]) < 1e-5); };
export const saysRoots = (c) => { const s = sizes(c); return s.length === c.length ? `All ${c.length} values are different.` : s.length === 1 ? "All values are equal." : `${s.length} different values, each at ${s[0]} roots.`; };

/** Where the counts stand beside points with the given places: inside large dots, or, if two points are close, beside small ones. */
export function marks(points) {
  const gap = (p, q) => Math.hypot(p[0] - q[0], p[1] - q[1]), least = Math.min(...points.flatMap((p, i) => points.slice(0, i).map((q) => gap(p, q)))), r = Math.min(17, least / 2 - 1);
  if (r >= 12) return { r, at: points, beside: false };
  const at = [];
  for (const p of points) {
    const free = (q) => (Math.max(Math.abs(q[0]), Math.abs(q[1])) > 188 ? -1 : Math.min(...points.map((z) => gap(z, q) - r), ...at.map((z) => gap(z, q) - 9)));
    at.push([18, 22, 26].flatMap((far) => range(24).map((k) => [p[0] + (r + far - 6) * Math.cos((Math.PI * k) / 12), p[1] + (r + far - 6) * Math.sin((Math.PI * k) / 12)])).reduce((a, b) => (free(b) > free(a) + 1e-9 ? b : a)));
  }
  return { r, at, beside: true };
}

/* Sums of cosines on [0, 2π]. */
export const goals = [
  { name: "|\\cos x|", f: (x) => Math.abs(Math.cos(x)) },
  { name: "|x - \\pi|", f: (x) => Math.abs(x - Math.PI) },
  { name: "\\sin x", f: Math.sin },
];
const N = 720;
/** The coefficients of the series of cosines, approximated with 720 midpoints. For n < 360 the sum of 1, cos x, …, cos nx is the best one in the mean on these points, before tiny coefficients are set to 0. cos kx is a polynomial in cos x of degree k. */
export function cosines(f, n) {
  const x = range(N).map((i) => (2 * Math.PI * (i + 0.5)) / N);
  return range(n + 1).map((k) => (x.reduce((s, u) => s + f(u) * Math.cos(k * u), 0) * (k ? 2 : 1)) / N).map((c) => (Math.abs(c) < 1e-9 ? 0 : c));
}
export const sum = (c, x) => c.reduce((s, a, k) => s + a * Math.cos(k * x), 0);
export const error = (f, c) => Math.max(...range(N + 1).map((i) => { const x = (2 * Math.PI * i) / N; return Math.abs(f(x) - sum(c, x)); }));
