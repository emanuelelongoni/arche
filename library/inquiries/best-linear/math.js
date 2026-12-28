// The mathematics of the pieces, without any drawing, so that check.mjs can test it.

/** The sheets. Each takes a place of the paper to a place on the table. */
const crease = [Math.cos(0.5), Math.sin(0.5)]; // the crease is the line of all p with p·crease = 0.2
export const besideCrease = ([x, y]) => x * crease[0] + y * crease[1] - 0.2;
export const sheets = {
  pulled: { name: "A pulled sheet", f: ([x, y]) => [x + Math.sin(2 * y) / 4, y + (x * x) / 5] },
  twisted: {
    name: "A twisted sheet",
    f: ([x, y]) => {
      const w = 0.45 * (x * x + y * y), c = Math.cos(w), s = Math.sin(w);
      return [c * x - s * y, s * x + c * y];
    },
  },
  folded: {
    name: "A folded sheet",
    f: ([x, y]) => {
      const d = Math.max(0, besideCrease([x, y]));
      return [x - 2 * d * crease[0], y - 2 * d * crease[1]];
    },
  },
};
/** The two arrows of the derivative at a, by a very small step to both sides. */
export const arrows = (f, [x, y], e = 1e-5) => {
  const d = (p, q) => [(p[0] - q[0]) / (2 * e), (p[1] - q[1]) / (2 * e)];
  return [d(f([x + e, y]), f([x - e, y])), d(f([x, y + e]), f([x, y - e]))];
};
/** The largest rest for steps of the length r, divided by r. */
export const rest = (f, a, r) => {
  const [u, v] = arrows(f, a), [p, q] = f(a);
  let most = 0;
  for (let i = 0; i < 90; i++) {
    const t = (i * Math.PI) / 45, h = r * Math.cos(t), k = r * Math.sin(t), [X, Y] = f([a[0] + h, a[1] + k]);
    most = Math.max(most, Math.hypot(X - p - h * u[0] - k * v[0], Y - q - h * u[1] - k * v[1]) / r);
  }
  return most;
};
/** The place of the paper (within 1.5) whose image is nearest to p. */
export const back = (f, p) => {
  let best = [0, 0], far = Infinity, c = [0, 0], w = 1.5;
  for (let round = 0; round < 4; round++) {
    for (let i = -20; i <= 20; i++)
      for (let j = -20; j <= 20; j++) {
        const a = [c[0] + (i * w) / 20, c[1] + (j * w) / 20].map((v) => Math.max(-1.5, Math.min(1.5, v))), q = f(a), d = Math.hypot(q[0] - p[0], q[1] - p[1]);
        if (d < far) (far = d), (best = a);
      }
    (c = best), (w /= 10);
  }
  return best;
};

/** Houses, in the units of the picture. */
export const houses = {
  three: { name: "Three houses", at: [[110, 330], [560, 390], [350, 70]] },
  flat: { name: "Three, nearly in a row", at: [[90, 330], [350, 230], [610, 340]] },
  four: { name: "Four houses", at: [[120, 100], [570, 140], [500, 400], [170, 360]] },
  five: { name: "Five houses", at: [[90, 240], [260, 70], [590, 110], [560, 390], [200, 410]] },
};
export const units = (list, [x, y]) => list.map(([a, b]) => [x - a, y - b]).map(([u, v]) => { const d = Math.hypot(u, v); return d < 1e-9 ? [0, 0] : [u / d, v / d]; });
export const total = (list, [x, y]) => list.reduce((s, [a, b]) => s + Math.hypot(x - a, y - b), 0);
/** The place with the least sum, by Weiszfeld's steps. */
export const best = (list) => {
  for (const [i, h] of list.entries()) {
    const s = units(list.filter((_, j) => j !== i), h).reduce((p, q) => [p[0] + q[0], p[1] + q[1]], [0, 0]);
    if (Math.hypot(...s) <= 1) return h;
  }
  let p = [list.reduce((s, h) => s + h[0], 0) / list.length, list.reduce((s, h) => s + h[1], 0) / list.length];
  for (let n = 0; n < 5000; n++) {
    let w = 0, x = 0, y = 0;
    for (const [a, b] of list) { const d = 1 / Math.max(1e-12, Math.hypot(p[0] - a, p[1] - b)); (w += d), (x += a * d), (y += b * d); }
    p = [x / w, y / w];
  }
  return p;
};

/** The beach: four strips, each 10 metres wide, with their speeds in metres per second; from (0, 0) to (50, 40). */
export const strips = [["Firm sand", 7], ["Soft sand", 4], ["Shallow water", 2], ["Deep water", 1.4]];
const xs = (c) => [0, ...c, 50];
export const time = (c) => strips.reduce((s, [, v], i) => s + Math.hypot(xs(c)[i + 1] - xs(c)[i], 10) / v, 0);
export const shares = (c) => strips.map(([, v], i) => { const d = xs(c)[i + 1] - xs(c)[i]; return d / Math.hypot(d, 10) / v; });
/** The fastest way: all numbers equal to s; find s by halving. */
export const fastest = () => {
  let lo = 0, hi = 1 / 7;
  const go = (s) => strips.map(([, v]) => (10 * s * v) / Math.sqrt(1 - (s * v) ** 2));
  for (let i = 0; i < 100; i++) { const m = (lo + hi) / 2; go(m).reduce((a, b) => a + b, 0) < 50 ? (lo = m) : (hi = m); }
  const w = go(lo);
  return [w[0], w[0] + w[1], w[0] + w[1] + w[2]];
};

/** The vase: the distance from the axis at the height z. */
export const TOP = 3, WIDE = 1;
export const radius = (z) => 0.72 + 0.28 * Math.cos((2 * Math.PI * (z - 1)) / 2.4);
export const slope = (z) => ((-0.28 * 2 * Math.PI) / 2.4) * Math.sin((2 * Math.PI * (z - 1)) / 2.4);
/** The tight string that leaves the widest circle at the angle a (degrees), as places [z, turn, speed upwards]. */
export const string = (a, long = 12, step = 0.005) => {
  const c = Math.cos((a * Math.PI) / 180);
  const f = ([z, , w]) => { const r = radius(z), s = slope(z), k = 1 / Math.sqrt(1 + s * s); return [w * k, c / (r * r), ((c * c) / r ** 3) * s * k]; };
  let p = [WIDE, 0, Math.sin((a * Math.PI) / 180)];
  const way = [p];
  const go = (p, k, h) => p.map((v, i) => v + h * k[i]);
  for (let i = 0; i < long / step; i++) {
    const k1 = f(p), k2 = f(go(p, k1, step / 2)), k3 = f(go(p, k2, step / 2)), k4 = f(go(p, k3, step));
    p = p.map((v, i) => v + (step / 6) * (k1[i] + 2 * k2[i] + 2 * k3[i] + k4[i]));
    if (p[0] > TOP || p[0] < 0) break;
    way.push(p);
  }
  return way;
};
/** The distance from the axis and the angle with the circle at a place of the string, calculated from two neighbouring places. */
export const measure = (way, i) => {
  const j = Math.min(way.length - 1, i + 1), k = Math.max(0, j - 2), A = way[k], B = way[j], z = (A[0] + B[0]) / 2, r = radius(z);
  const up = (B[0] - A[0]) * Math.sqrt(1 + slope(z) ** 2), round = (B[1] - A[1]) * r;
  return { r, angle: Math.atan2(up, round) };
};

/** Polygons without dents, counterclockwise with y upwards. */
export const shapes = {
  triangle: { name: "Triangle", at: [[0, 0], [260, 0], [70, 200]] },
  square: { name: "Square", at: [[0, 0], [200, 0], [200, 200], [0, 200]] },
  six: { name: "Six corners", at: [[40, 0], [200, 10], [270, 110], [210, 200], [80, 210], [0, 110]] },
};
export const area = (p) => p.reduce((s, [x, y], i) => { const [u, v] = p[(i + 1) % p.length]; return s + x * v - y * u; }, 0) / 2;
export const edge = (p) => p.reduce((s, [x, y], i) => { const [u, v] = p[(i + 1) % p.length]; return s + Math.hypot(u - x, v - y); }, 0);
/** For each corner the directions (angles) of the outward normals before and after it. */
export const turns = (p) => p.map(([x, y], i) => {
  const [a, b] = p[(i + p.length - 1) % p.length], [u, v] = p[(i + 1) % p.length];
  const s = Math.atan2(y - b, x - a) - Math.PI / 2;
  let e = Math.atan2(v - y, u - x) - Math.PI / 2;
  while (e < s) e += 2 * Math.PI;
  return [s, e];
});

/** The zeros of (x-1)...(x-20) + d x^19, as [real, imaginary], by the method of Aberth. */
const mul = (a, b) => [a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0]], div = (a, b) => { const m = b[0] ** 2 + b[1] ** 2; return [(a[0] * b[0] + a[1] * b[1]) / m, (a[1] * b[0] - a[0] * b[1]) / m]; };
const add = (a, b) => [a[0] + b[0], a[1] + b[1]], sub = (a, b) => [a[0] - b[0], a[1] - b[1]];
export const zeros = (d) => {
  if (!d) return Array.from({ length: 20 }, (_, i) => [i + 1, 0]);
  let r = Array.from({ length: 20 }, (_, i) => [i + 1.03, 0.4 * Math.cos(2 * i + 1)]);
  for (let n = 0; n < 400; n++) {
    let most = 0;
    r = r.map((z, i) => {
      // f / f' with f = P + d z^19 and P'/P = sum 1/(z - k); everything is divided by z^19
      let P = [1, 0], L = [0, 0];
      for (let k = 1; k <= 20; k++) {
        const w = sub(z, [k, 0]);
        if (Math.hypot(...w) < 1e-14) w[0] = 1e-14;
        P = mul(P, k <= 19 ? div(w, z) : w);
        L = add(L, div([1, 0], w));
      }
      const f = add(P, [d, 0]), g = add(mul(P, L), mul([19 * d, 0], div([1, 0], z)));
      let s = [0, 0];
      r.forEach((y, j) => j !== i && (s = add(s, div([1, 0], sub(z, y)))));
      const N = div(f, g), step = div(N, sub([1, 0], mul(N, s)));
      if (!Number.isFinite(step[0])) return z;
      most = Math.max(most, Math.hypot(...step));
      return sub(z, step);
    });
    if (most < 1e-12) break;
  }
  return r.sort((a, b) => a[0] - b[0] || a[1] - b[1]);
};
/** How fast the zero r moves when the coefficient of x^19 changes. */
export const speed = (r) => { let s = 1; for (let k = 1; k <= 20; k++) if (k !== r) s /= Math.abs(r - k); return r ** 19 * s; };

/** The plates, in the units of the picture. */
export const plates = {
  rectangle: { name: "Rectangle", at: [[60, 70], [640, 70], [640, 390], [60, 390]] },
  triangle: { name: "Triangle", at: [[60, 400], [640, 400], [430, 40]] },
  corner: { name: "With a corner inside", at: [[60, 40], [330, 40], [330, 210], [640, 210], [640, 400], [60, 400]] },
};
export const inside = (p, [x, y]) => p.reduce((c, [a, b], i) => { const [u, v] = p[(i + 1) % p.length]; return b > y !== v > y && x < ((u - a) * (y - b)) / (v - b) + a ? !c : c; }, false);
/** For each side its nearest point to P and the distance, the nearest first. */
export const feet = (p, [x, y]) => p.map(([a, b], i) => {
  const [u, v] = p[(i + 1) % p.length], m = (u - a) ** 2 + (v - b) ** 2, t = Math.max(0, Math.min(1, ((x - a) * (u - a) + (y - b) * (v - b)) / m)), n = [a + t * (u - a), b + t * (v - b)];
  return { n, d: Math.hypot(x - n[0], y - n[1]) };
}).sort((s, t) => s.d - t.d);
/** The nearest points, different ones, up to a tolerance. */
export const nearest = (p, P, tol) => feet(p, P).filter((f, i, all) => f.d <= all[0].d + tol && all.findIndex((g) => Math.hypot(g.n[0] - f.n[0], g.n[1] - f.n[1]) < Math.max(1, 0.05 * f.d)) === i);
