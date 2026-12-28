// The mathematics of the pieces, without any drawing.

/** The distance between the two wheels, in the units of the picture. One metre is 85 units. */
export const FRAME = 95, METRE = 85;
/** The place of the rear wheel. The parameter u grows in the direction of the ride, from right to left. */
export const rear = (u) => [760 - 9 * u, 165 + 48 * Math.sin(u / 15) + 9 * Math.sin(u / 7 + 1)];
export const rearWay = (u) => [-9, (48 / 15) * Math.cos(u / 15) + (9 / 7) * Math.cos(u / 7 + 1)];
export const front = (u) => {
  const [x, y] = rear(u), [a, b] = rearWay(u), d = Math.hypot(a, b);
  return [x + (FRAME * a) / d, y + (FRAME * b) / d];
};
const STEP = 0.1, LAST = 1000;
export const tracks = [front, rear].map((f) => Array.from({ length: LAST + 1 }, (_, i) => f(i * STEP)));
/** From the point number i of one track, along its direction: all distances to the other track, ahead and behind, the nearest first. */
export function reach(which, i) {
  const own = tracks[which], other = tracks[1 - which], [x, y] = own[i], a = own[i + 1], b = own[i - 1], d = Math.hypot(a[0] - b[0], a[1] - b[1]), t = [(a[0] - b[0]) / d, (a[1] - b[1]) / d];
  const ahead = [], behind = [];
  for (let j = 1; j < other.length; j++) {
    const [p, q] = other[j - 1], [r, s] = other[j], f = (r - p) * t[1] - (s - q) * t[0];
    if (!f) continue;
    const c = ((x - p) * t[1] - (y - q) * t[0]) / f;
    if (c < 0 || c >= 1) continue;
    const l = (p + c * (r - p) - x) * t[0] + (q + c * (s - q) - y) * t[1];
    (l > 0 ? ahead : behind).push(Math.abs(l));
  }
  for (const list of [ahead, behind]) list.sort((p, q) => p - q);
  return { at: [x, y], way: t, ahead, behind };
}

/** c0 + c1·2^x + c2·4^x + c3·8^x, and how many different zeros it has. */
export const mix = (c, x) => c.reduce((s, v, i) => s + v * 2 ** (i * x), 0);
const at = (p, u) => p.reduceRight((s, v) => s * u + v, 0);
const cut = (p) => {
  p = [...p];
  while (p.length && Math.abs(p.at(-1)) < 1e-9) p.pop();
  return p;
};
const rest = (a, b) => {
  a = [...a];
  while (a.length >= b.length) {
    const f = a.at(-1) / b.at(-1), k = a.length - b.length;
    b.forEach((v, i) => (a[i + k] -= f * v));
    a.pop();
  }
  return cut(a);
};
/** The number of different positive zeros of a polynomial with whole numbers in front, by Sturm's theorem. null if all are 0. */
export function zeros(c) {
  let p = cut(c);
  if (!p.length) return null;
  while (p[0] === 0) p.shift();
  const chain = [p];
  let q = cut(p.slice(1).map((v, i) => v * (i + 1)));
  while (q.length) {
    chain.push(q);
    q = rest(chain.at(-2), q).map((v) => -v);
  }
  const turns = (list) => list.filter(Boolean).reduce((n, v, i, a) => n + (i && v > 0 !== a[i - 1] > 0 ? 1 : 0), 0);
  return turns(chain.map((r) => r[0])) - turns(chain.map((r) => r.at(-1)));
}

/** The k-th differences of n^a, for `many` numbers n from `from` on. */
export function rows(a, from, many, deep) {
  const out = [Array.from({ length: many }, (_, i) => (from + i) ** a)];
  for (let k = 0; k < deep; k++) out.push(out.at(-1).slice(1).map((v, i) => v - out.at(-1)[i]));
  return out;
}

/** The curves that threads and ladder draw, and the lines: [end on the horizontal axis, end on the vertical axis]. */
export const frames = {
  threads: { line: (c) => [10 * c, 10 - 10 * c], end: 10, curve: (x) => (Math.sqrt(10) - Math.sqrt(x)) ** 2, best: (x) => Math.sqrt(x / 10) },
  ladder: { line: (c) => [Math.sin((c * Math.PI) / 2), Math.cos((c * Math.PI) / 2)], end: 1, curve: (x) => (1 - Math.cbrt(x) ** 2) ** 1.5, best: (x) => (Math.asin(Math.cbrt(x)) * 2) / Math.PI },
};
export const over = ([a, b], x) => (x <= a ? b * (1 - x / a) : -Infinity);

/** The corners of the stage n of the staircase. */
export function stairs(n) {
  if (!n) return [[0, 0], [1, 1]];
  const p = stairs(n - 1);
  return [...p.map(([x, y]) => [x / 3, y / 2]), ...p.map(([x, y]) => [(x + 2) / 3, (y + 1) / 2])];
}

/** A ride: start at the place x with the speed v, then pieces of time of the length `tick` with constant acceleration. */
export function ride(x, v, pushes, tick) {
  const path = [], speeds = [v];
  let far = Math.abs(x), t = 0;
  for (const a of pushes) {
    for (let i = 0; i < 12; i++) {
      const s = (tick * i) / 12;
      path.push([t + s, x + v * s + (a * s * s) / 2]);
    }
    const turn = a ? -v / a : -1;
    if (turn > 0 && turn < tick) far = Math.max(far, Math.abs(x + (v * turn) / 2));
    x += v * tick + (a * tick * tick) / 2;
    v += a * tick;
    t += tick;
    far = Math.max(far, Math.abs(x));
    speeds.push(v);
  }
  path.push([t, x]);
  return { path, far, speeds };
}

/** All zeros of the polynomial with the numbers c (complex, highest power first, the first one 1), by the method of Durand and Kerner. */
const mul = ([a, b], [c, d]) => [a * c - b * d, a * d + b * c], sub = ([a, b], [c, d]) => [a - c, b - d];
const div = ([a, b], [c, d]) => ((n) => [(a * c + b * d) / n, (b * c - a * d) / n])(c * c + d * d);
export function solve(c) {
  const n = c.length - 1, size = 1 + Math.max(...c.slice(1).map((v) => Math.hypot(...v)));
  let z = Array.from({ length: n }, (_, k) => [size * 0.6 * Math.cos((2 * Math.PI * k) / n + 0.4), size * 0.6 * Math.sin((2 * Math.PI * k) / n + 0.4)]);
  for (let step = 0; step < 400; step++) {
    let most = 0;
    z.forEach((w, i) => {
      const top = c.reduce((s, v) => { const m = mul(s, w); return [m[0] + v[0], m[1] + v[1]]; }, [0, 0]);
      let low = [1, 0];
      z.forEach((u, j) => j !== i && (low = mul(low, sub(w, u))));
      if (Math.hypot(...low) < 1e-14) low = [1e-14, 0];
      const d = div(top, low);
      z[i] = sub(w, d);
      most = Math.max(most, Math.hypot(...d));
    });
    if (most < 1e-13) break;
  }
  return z;
}
/** The zeros of the slope of the polynomial that has the zeros z. */
export function slopeZeros(z) {
  let c = [[1, 0]];
  for (const w of z) c = [...c, [0, 0]].map((v, i) => (i ? sub(v, mul(c[i - 1], w)) : v));
  const n = z.length;
  return solve(c.slice(0, n).map((v, i) => v.map((t) => (t * (n - i)) / n)));
}
/** The corners of the smallest convex figure around the points, in order. */
export function hull(points) {
  const p = [...points].sort((a, b) => a[0] - b[0] || a[1] - b[1]), turn = (a, b, c) => (b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0]);
  const half = (list) => list.reduce((h, q) => {
    while (h.length > 1 && turn(h.at(-2), h.at(-1), q) <= 0) h.pop();
    return [...h, q];
  }, []);
  return [...half(p).slice(0, -1), ...half(p.reverse()).slice(0, -1)];
}
