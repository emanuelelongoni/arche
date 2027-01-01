// The mathematics behind the pieces, without a page, so that check.mjs can test it.
// A motion of the plane is [[a, b], [c, d], [x, y]]: v goes to (a v1 + b v2 + x, c v1 + d v2 + y).
export const act = ([[a, b], [c, d], [x, y]], [u, v]) => [a * u + b * v + x, c * u + d * v + y];
/** First h, then g. */
export const after = (g, h) => {
  const [[a, b], [c, d]] = g, [[p, q], [r, s]] = h;
  return [[a * p + b * r, a * q + b * s], [c * p + d * r, c * q + d * s], act(g, h[2])];
};
export const none = [[1, 0], [0, 1], [0, 0]];
export const point = ([x, y]) => [[-1, 0], [0, -1], [2 * x, 2 * y]];
/** The reflection in the line through p with the direction d. */
export const mirror = ([x, y], [u, v]) => {
  const l = u * u + v * v, c = (u * u - v * v) / l, s = (2 * u * v) / l;
  return [[c, s], [s, -c], [x - c * x - s * y, y - s * x + c * y]];
};
export const turn = (deg) => {
  const t = (deg * Math.PI) / 180;
  return [[Math.cos(t), -Math.sin(t)], [Math.sin(t), Math.cos(t)], [0, 0]];
};
export const alike = (g, h, e = 1e-9) => g.flat().every((x, i) => Math.abs(x - h.flat()[i]) < e);
/** How often one must repeat g until it is nothing; Infinity if not within 12 times. */
export const repeats = (g) => {
  let k = 1;
  for (let h = g; k <= 12; k++, h = after(g, h)) if (alike(h, none)) return k;
  return Infinity;
};

/** The eight motions of the box, under letters in a mixed order. */
export const box = [
  { letter: "k", kind: "line", at: [0, 0], way: [1, 1] },
  { letter: "m", kind: "point", at: [2, 0] },
  { letter: "p", kind: "line", at: [0, 0], way: [0, 1] },
  { letter: "r", kind: "point", at: [1, 1] },
  { letter: "s", kind: "point", at: [0, 0] },
  { letter: "t", kind: "line", at: [0, 0], way: [1, 0] },
  { letter: "x", kind: "point", at: [2, 2] },
  { letter: "z", kind: "line", at: [2, 0], way: [0, 1] },
];
export const motion = (m) => (m.kind === "point" ? point(m.at) : mirror(m.at, m.way));
export const boxTable = () => box.map((a) => box.map((b) => repeats(after(motion(a), motion(b)))));

// ---- Points
export const mid = (p, q) => [(p[0] + q[0]) / 2, (p[1] + q[1]) / 2];
export const far = (p, q) => Math.hypot(p[0] - q[0], p[1] - q[1]);
export const crossing = ([p, u], [q, v]) => {
  const n = u[0] * v[1] - u[1] * v[0];
  if (Math.abs(n) < 1e-9 * Math.hypot(...u) * Math.hypot(...v)) return null;
  const t = ((q[0] - p[0]) * v[1] - (q[1] - p[1]) * v[0]) / n;
  return [p[0] + t * u[0], p[1] + t * u[1]];
};
/** The line in the middle between p and q, as [point, direction]. */
export const middleLine = (p, q) => [mid(p, q), [p[1] - q[1], q[0] - p[0]]];
/** The way from a by half turns about the points of the list: all corners, the last one too. */
export const round = (a, list) => list.reduce((way, m) => [...way, act(point(m), way.at(-1))], [a]);
/** Where the last point of a way lies, seen from the first corner. */
export const beside = ([x, y], [u, v]) => {
  const part = (d, more, less) => (d ? `${Math.abs(d)} unit${Math.abs(d) === 1 ? "" : "s"} ${d > 0 ? more : less}` : "");
  return [part(Math.round(u - x), "to the right of", "to the left of"), part(Math.round(v - y), "below", "above")].filter(Boolean).join(" and ");
};

// ---- Numbers a + b sqrt(2), as [a, b].
export const R2 = Math.SQRT2;
export const add = ([a, b], [c, d]) => [a + c, b + d];
export const minus = ([a, b], [c, d]) => [a - c, b - d];
export const mul = ([a, b], [c, d]) => [a * c + 2 * b * d, a * d + b * c];
export const over = (x, [c, d]) => {
  const n = c * c - 2 * d * d;
  return mul(x, [c / n, -d / n]);
};
export const value = ([a, b]) => a + b * R2;
export const other = ([a, b]) => [a, -b];
export const see = (p) => p.map(value);
/** The foot of the perpendicular from c to the line ab. All in pairs of numbers. */
export const foot = (a, b, c) => {
  const d = [minus(b[0], a[0]), minus(b[1], a[1])], e = [minus(c[0], a[0]), minus(c[1], a[1])];
  const t = over(add(mul(d[0], e[0]), mul(d[1], e[1])), add(mul(d[0], d[0]), mul(d[1], d[1])));
  return [add(a[0], mul(t, d[0])), add(a[1], mul(t, d[1]))];
};
export const half = (p, q) => [0, 1].map((i) => mul(add(p[i], q[i]), [0.5, 0]));
/** a + b sqrt(2) as it is written. */
export const say = ([a, b]) => {
  if (!b) return `${a}`.replace("-", "−");
  const r = `${Math.abs(b) === 1 ? "" : Math.abs(b)}√2`;
  return a ? `${a} ${b < 0 ? "−" : "+"} ${r}`.replace("-", "−") : `${b < 0 ? "−" : ""}${r}`;
};

/** A place in the plane with two decimals. */
export const place = (p) => { const r = p.map((v) => +v.toFixed(2) || 0); return `${far(p, r) < 1e-9 ? "" : "about "}(${r.join(", ").replaceAll("-", "−")})`; };
/** Where a mark is on the sheet on which the mark of a point may cover it. `points` holds pairs of a point and its letter, `d` is the smallest distance at which nothing is covered. */
export const sayCovered = (name, p, points, d) => {
  const side = (change, w) => {
    const by = points.filter(([q]) => far(see(change(p)), see(change(q))) < d).map(([, l]) => l);
    return by.length ? `On the ${w} the ${name} lies very near ${by.length > 2 ? `${by.slice(0, -1).join(", ")} and ${by.at(-1)}` : by.join(" and ")} and may be covered. It is at ${place(see(change(p)))}.` : "";
  };
  return [side((q) => q, "left"), side((q) => q.map(other), "right")].filter(Boolean).join(" ");
};

// ---- Stars
export const corner = (n, k) => [Math.cos((2 * Math.PI * k) / n), Math.sin((2 * Math.PI * k) / n)];
const gcd = (a, b) => (b ? gcd(b, a % b) : a);
export const steps = (n) => Array.from({ length: (n - 1) / 2 }, (_, i) => i + 1).filter((k) => gcd(n, k) === 1);

// ---- Dials: two turns, in full turns. home(k) says whether k steps lead home.
export const dials = {
  fifth: { left: 1 / 5, right: 2 / 5, names: ["1/5", "2/5"], home: [5, 5] },
  root: { left: Math.SQRT2 - 1, right: Math.sqrt(3) - 1, names: ["√2", "√3"], home: [0, 0] },
  sixth: { left: 1 / 6, right: 1 / 3, names: ["1/6", "1/3"], home: [6, 3] },
  mixed: { left: 1 / 8, right: 3 / 8, names: ["1/8", "3/8"], home: [8, 8] },
};
export const isHome = (h, k) => k === 0 || (h > 0 && k % h === 0);
export const sayDials = (d, k) => {
  const [l, r] = d.home.map((h) => isHome(h, k)), one = `After ${k} ${k === 1 ? "step" : "steps"}`;
  if (!k) return "Both pointers are home.";
  if (k === 60 && !d.home[0]) return "After 60 steps neither pointer is home. We stop here, but it would go on like this for ever, for √2 and √3 are not fractions.";
  if (l && r) return `${one} both pointers are home.${k === 60 ? " We stop here." : ""}`;
  if (l || r) return `${one} only the ${l ? "left" : "right"} pointer is home. The table can tell the two turns apart.${k === 60 ? " We stop here." : ""}`;
  return `${one} neither pointer is home.${k === 60 ? " We stop here." : ""}`;
};

// ---- The ball. The images of [1,0,0], [0,1,0], [0,0,1] are at home; the other two are [1, a, 0] and [1, 0, b] with a, b = 1 or -1.
export const ballAxes = ([a, b]) => [[1, 0, 0], [0, 1, 0], [0, 0, 1], [1, a, 0], [1, 0, b]];
export const halfTurn = (n) => (v) => {
  const t = (2 * n.reduce((s, x, i) => s + x * v[i], 0)) / n.reduce((s, x) => s + x * x, 0);
  return v.map((x, i) => t * n[i] - x);
};
/** What the half turn about axis i = 1, 2, 3 makes of the two signs. */
export const ballTurn = (flips, i) => {
  const [, , , u, v] = ballAxes(flips).map(halfTurn(ballAxes([1, 1])[i - 1]));
  return [u[1] / u[0], v[2] / v[0]];
};
/** The angle between two axes, in degrees. Rounding must not push the cosine above 1. */
export const axesAngle = (a, b) => (Math.acos(Math.min(1, Math.abs(a.reduce((s, x, i) => s + x * b[i], 0)) / Math.hypot(...a) / Math.hypot(...b))) * 180) / Math.PI;
export const ballHome = ([a, b]) => a === 1 && b === 1;
