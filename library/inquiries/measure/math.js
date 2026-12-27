// The mathematics behind the pieces, without a page, so that check.mjs can test it.

export const area = (p) => p.reduce((s, [x, y], i) => ((q) => s + (x * q[1] - q[0] * y) / 2)(p[(i + 1) % p.length]), 0);

/** The four pieces of a square with the side a + b, as they lie in the square, and how each moves into the rectangle a by 2a + b:
 *  the corner `from` goes to `to`, and the piece turns about it by `turn` (in degrees). */
export function puzzle(a, b) {
  const s = a + b;
  return [
    { at: [[0, a], [s, a], [s, s]], from: [s, a], to: [s, 0], turn: 0 },
    { at: [[s, s], [0, s], [0, a]], from: [0, s], to: [a, a], turn: 0 },
    { at: [[a, 0], [s, 0], [s, a], [b, a]], from: [s, 0], to: [s, 0], turn: -90 },
    { at: [[0, 0], [a, 0], [b, a], [0, a]], from: [0, a], to: [a, a], turn: -90 },
  ];
}
export const moved = ({ at, from, to, turn }, u = 1) => {
  const w = (turn * u * Math.PI) / 180, c = Math.cos(w), d = Math.sin(w);
  return at.map(([x, y]) => [x - from[0], y - from[1]]).map(([x, y]) => [from[0] + (to[0] - from[0]) * u + c * x - d * y, from[1] + (to[1] - from[1]) * u + d * x + c * y]);
};
/** What is left open between the two halves of the rectangle. Its area is negative if the halves overlap. */
export const gap = (a, b) => [[0, 0], [a + b, b], [2 * a + b, a], [a, a - b]];

/** The common part of two convex polygons that go round counterclockwise. */
export function meet(p, q) {
  let out = p;
  q.forEach(([ax, ay], i) => {
    const [bx, by] = q[(i + 1) % q.length], side = ([x, y]) => (bx - ax) * (y - ay) - (by - ay) * (x - ax);
    const now = out;
    out = [];
    now.forEach((u, j) => {
      const v = now[(j + 1) % now.length], su = side(u), sv = side(v);
      if (su >= 0) out.push(u);
      if (su * sv < 0) out.push([0, 1].map((k) => u[k] + ((v[k] - u[k]) * su) / (su - sv)));
    });
  });
  return out;
}
export const shift = (p, [x, y]) => p.map(([u, v]) => [u + x, v + y]);
export const lean = (a, b, k) => [[0, 0], [a, 0], [a + k, b], [k, b]];
/** The rectangle a by b, cut by the leaning tiles: each piece, and the shift m·a that brings it into the first leaning tile. */
export function recut(a, b, k) {
  const all = [];
  for (let m = -Math.ceil(k / a) - 1; m <= 1; m++) {
    const at = meet(lean(a, b, 0), shift(lean(a, b, k), [m * a, 0]));
    if (at.length > 2 && area(at) > 1e-9) all.push({ at, back: [-m * a, 0] });
  }
  return all;
}

/** Figures for counting, round the centre (0, 0), with their areas. */
const cat = [[-0.8, -1], [0.8, -1], [0.95, 0.1], [0.9, 1.15], [0.4, 0.65], [-0.4, 0.65], [-0.9, 1.15], [-0.95, 0.1]];
const within = (p) => (x, y) => {
  let odd = false;
  p.forEach(([ax, ay], i) => {
    const [bx, by] = p[(i + 1) % p.length];
    if (ay > y !== by > y && x < ax + ((y - ay) * (bx - ax)) / (by - ay)) odd = !odd;
  });
  return odd;
};
const box = [[-0.9, -0.9], [0.9, -0.9], [0.9, 0.9], [-0.9, 0.9]];
export const figures = {
  square: { name: "A square", edge: box, has: within(box), size: area(box) },
  disc: { name: "A disc", edge: Array.from({ length: 120 }, (_, i) => [Math.cos((i * Math.PI) / 60), Math.sin((i * Math.PI) / 60)]), has: (x, y) => x * x + y * y < 1, size: Math.PI },
  cat: { name: "A cat", edge: cat, has: within(cat), size: area(cat) },
};
/** The dots with the distance 1/n in a figure that is turned by w. The dots do not stand on its centre. */
export function dots(fig, n, w, each) {
  const c = Math.cos(w), d = Math.sin(w), r = Math.ceil(1.6 * n);
  let count = 0;
  for (let i = -r; i <= r; i++)
    for (let j = -r; j <= r; j++) {
      const x = (i + 0.31) / n, y = (j + 0.17) / n, on = fig.has(c * x + d * y, c * y - d * x);
      count += on;
      each?.(x, y, on);
    }
  return count;
}

/** Painted cells of a sheet of `w` by `h` unit squares, each with q by q cells: how often each cell of the one tile is covered. */
export function pile(sheet, w, h, q) {
  const tile = new Uint8Array(q * q);
  for (let y = 0; y < h * q; y++) for (let x = 0; x < w * q; x++) tile[(y % q) * q + (x % q)] += sheet[y * w * q + x];
  return tile;
}

/** What was paid within [a, b]. */
export const paid = (cover, a, b) => cover.reduce((s, [u, v]) => s + Math.max(0, Math.min(v, b) - Math.max(u, a)), 0);
/** The half of [a, b] in which less was paid. */
export const half = (cover, [a, b]) => {
  const m = (a + b) / 2;
  return paid(cover, a, m) <= paid(cover, m, b) ? [a, m] : [m, b];
};
export function fractions(n) {
  const all = [], gcd = (a, b) => (b ? gcd(b, a % b) : a);
  for (let q = 2; all.length < n; q++) for (let p = 1; p < q && all.length < n; p++) if (gcd(p, q) === 1) all.push([p, q]);
  return all;
}

/** For each beginning with n tosses: does it contain the pattern? */
export const contains = (n, pattern) => Array.from({ length: 2 ** n }, (_, i) => i.toString(2).padStart(n, "0").includes(pattern));
/** The chance that the pattern comes within the first n tosses. */
export function chance(n, pattern) {
  const L = pattern.length, next = (k, c) => {
    let s = pattern.slice(0, k) + c;
    while (!pattern.startsWith(s)) s = s.slice(1);
    return s.length;
  };
  let p = Array(L + 1).fill(0);
  p[0] = 1;
  for (let i = 0; i < n; i++) {
    const q = Array(L + 1).fill(0);
    p.forEach((v, k) => (k === L ? (q[L] += v) : ["0", "1"].forEach((c) => (q[next(k, c)] += v / 2))));
    p = q;
  }
  return p[L];
}

/** Reduced words: a, b and the turns back A, B. */
export const back = { a: "A", A: "a", b: "B", B: "b" };
export function words(n) {
  const all = [""];
  for (let i = 0; i < all.length; i++) if (all[i].length < n) for (const c of "aAbB") if (back[c] !== all[i][0]) all.push(c + all[i]);
  return all;
}
export const before = (c, w) => (w[0] === back[c] ? w.slice(1) : c + w);
const turns = { a: ([x, y, z]) => [(3 * x - 4 * y) / 5, (4 * x + 3 * y) / 5, z], A: ([x, y, z]) => [(3 * x + 4 * y) / 5, (3 * y - 4 * x) / 5, z], b: ([x, y, z]) => [x, (3 * y - 4 * z) / 5, (4 * y + 3 * z) / 5], B: ([x, y, z]) => [x, (3 * y + 4 * z) / 5, (3 * z - 4 * y) / 5] };
export const move = (w, p) => [...w].reduceRight((q, c) => turns[c](q), p);
/** A turn by the part u of the angle of a, or of b. */
export const part = (c, u, [x, y, z]) => {
  const w = u * Math.acos(0.6), k = Math.cos(w), s = Math.sin(w);
  return c === "a" ? [k * x - s * y, s * x + k * y, z] : [x, k * y - s * z, s * y + k * z];
};
export const start = [0.36, 0.48, 0.8].map((v, i) => v + [0.11, -0.07, 0][i]).map((v, _, p) => v / Math.hypot(...p));
/** On the circle of length 1: the place to which a word leads, with two turns that have nothing to do with each other. */
export const around = (w) => {
  const n = (c) => w.split(c).length - w.split(back[c]).length, x = n("a") * Math.SQRT2 + n("b") * Math.sqrt(3);
  return x - Math.floor(x);
};
