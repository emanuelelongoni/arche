// The mathematics of the pieces.
export const P = [8, 1, 6, 3, 5, 7, 4, 9, 2], Q = [4, 3, 8, 9, 5, 1, 2, 7, 6];
export const mixed = (p, q, r) => P.map((x, i) => p * x + q * Q[i] + r);
export const lines = [[0, 1, 2], [3, 4, 5], [6, 7, 8], [0, 3, 6], [1, 4, 7], [2, 5, 8], [0, 4, 8], [2, 4, 6]];
export const goals = [[1, -2, 7], [-1, 1, 5], [2, -1, -3]];

// Rules: what they do, and the ruler on which they are adding.
export const rules = {
  plain: { of: (x, y) => x + y, phi: (x) => x, back: (u) => u, marks: [-2, -1.5, -1, -0.5, 0, 0.5, 1, 1.5, 2], lo: -2, hi: 2, name: "plus" },
  discount: { of: (x, y) => x + y - x * y, phi: (x) => -Math.log(1 - x), back: (u) => 1 - Math.exp(-u), marks: [-2, -1, -0.5, 0, 0.3, 0.5, 0.7, 0.8, 0.9], lo: -1, hi: 2.4 },
  speed: { of: (x, y) => (x + y) / (1 + x * y), phi: (x) => 0.5 * Math.log((1 + x) / (1 - x)), back: (u) => Math.tanh(u), marks: [-0.95, -0.9, -0.8, -0.5, 0, 0.5, 0.8, 0.9, 0.95], lo: -2, hi: 2 },
};

export const gcd = (a, b) => (b ? gcd(b, a % b) : a);
export const visited = (n, k) => { const l = [0]; for (let h = k % n; h; h = (h + k) % n) l.push(h); return l; };

// Knots: a closed curve in space, drawn from above.
const T = 2 * Math.PI;
export const curves = {
  one: { at: (t) => [Math.sin(t) + 2 * Math.sin(2 * t), Math.cos(t) - 2 * Math.cos(2 * t), -Math.sin(3 * t)] },
  two: { at: (t) => [Math.sin(t) + 2 * Math.sin(2 * t), Math.cos(t) - 2 * Math.cos(2 * t), 0.6 - Math.cos(t - 0.3)] },
  three: { at: (t) => [(2 + Math.cos(2 * t)) * Math.cos(3 * t), (2 + Math.cos(2 * t)) * Math.sin(3 * t), Math.sin(4 * t)] },
};
export const ring = (p, q) => ({ at: (t) => [(2.4 + Math.cos(q * t)) * Math.cos(p * t), (2.4 + Math.cos(q * t)) * Math.sin(p * t), Math.sin(q * t)] });
/** The crossings [t above, t below, x, y], and for each the arcs [above, below, below]; arc k runs from gap k to gap k + 1. */
export function drawing({ at }, n = 720) {
  const t = (i) => ((i + 0.37) / n) * T, pts = Array.from({ length: n }, (_, i) => at(t(i))), found = [];
  for (let i = 0; i < n; i++)
    for (let j = i + 2; j < n; j++) {
      if (i === 0 && j === n - 1) continue;
      const a = pts[i], b = pts[(i + 1) % n], c = pts[j], d = pts[(j + 1) % n];
      const r = [b[0] - a[0], b[1] - a[1]], s = [d[0] - c[0], d[1] - c[1]], D = r[0] * s[1] - r[1] * s[0];
      if (Math.abs(D) < 1e-12) continue;
      const u = ((c[0] - a[0]) * s[1] - (c[1] - a[1]) * s[0]) / D, v = ((c[0] - a[0]) * r[1] - (c[1] - a[1]) * r[0]) / D;
      if (u < 0 || u >= 1 || v < 0 || v >= 1) continue;
      const zi = a[2] + u * (b[2] - a[2]), zj = c[2] + v * (d[2] - c[2]), up = zi > zj;
      found.push({ over: up ? i + u : j + v, under: up ? j + v : i + u, at: [a[0] + u * r[0], a[1] + u * r[1]] });
    }
  const gaps = found.map((c) => c.under).sort((x, y) => x - y), m = gaps.length;
  const arc = (x) => { let k = gaps.findIndex((g) => g > x); if (k < 0) k = m; return (k - 1 + m) % m; };
  const crossings = found.map((c) => { const k = gaps.indexOf(c.under); return { at: c.at, arcs: [arc(c.over), (k - 1 + m) % m, k] }; });
  // the line of each arc, with a little room at both ends
  const room = 11, paths = gaps.map((g, k) => {
    const to = k + 1 < m ? gaps[k + 1] : gaps[0] + n, l = [];
    for (let i = Math.ceil(g + room); i <= to - room; i++) l.push(pts[i % n].slice(0, 2));
    return l;
  });
  return { crossings, paths, m };
}
export const holds = (c, col, p) => (2 * col[c.arcs[0]] - col[c.arcs[1]] - col[c.arcs[2]] + 2 * p) % p === 0;
export const good = (d, col, p) => d.crossings.every((c) => holds(c, col, p));
/** The number of colourings modulo p, by elimination: p to the number of free arcs. */
export function free(d, p) {
  const M = d.crossings.map((c) => { const r = Array(d.m).fill(0); r[c.arcs[0]] += 2; r[c.arcs[1]] -= 1; r[c.arcs[2]] -= 1; return r.map((x) => ((x % p) + p) % p); });
  let rank = 0;
  for (let j = 0; j < d.m && rank < M.length; j++) {
    const i = M.findIndex((r, k) => k >= rank && r[j]);
    if (i < 0) continue;
    [M[rank], M[i]] = [M[i], M[rank]];
    const w = M[rank]; let inv = 1; while ((inv * w[j]) % p !== 1) inv++;
    M[rank] = w.map((x) => (x * inv) % p);
    M.forEach((r, k) => k !== rank && r[j] && (M[k] = r.map((x, l) => (((x - r[j] * M[rank][l]) % p) + p) % p)));
    rank++;
  }
  return d.m - rank;
}

// Circles [x, y, r]
export const value = ([u, v, r], [x, y]) => (x - u) ** 2 + (y - v) ** 2 - r * r;
/** The line a x + b y = c on which two circles have the same value. */
export const chord = ([u, v, r], [s, t, q]) => [2 * (u - s), 2 * (v - t), u * u + v * v - r * r - s * s - t * t + q * q];
export const meet = ([a, b, c], [d, e, f]) => { const D = a * e - b * d; return Math.abs(D) < 1e-6 ? null : [(c * e - b * f) / D, (a * f - c * d) / D]; };
export const cross = (a, b) => { const d = Math.hypot(a[0] - b[0], a[1] - b[1]); return d < a[2] + b[2] && d > Math.abs(a[2] - b[2]); };

// Lights as amounts of the three lamps; the last one is out of their reach.
export const lights = [[0.75, 0.55, 0], [0.35, 0.05, 0.6], [-0.4, 0.6, 0.55]];
export const near = (a, b, e = 0.026) => a.every((x, i) => Math.abs(x - b[i]) <= e);
const gamma = (x) => (x <= 0.0031308 ? 12.92 * x : 1.055 * x ** (1 / 2.4) - 0.055);
export const shown = (c) => `rgb(${c.map((x) => Math.round(255 * gamma(Math.max(0, Math.min(1, x))))).join(" ")})`;

// Lines through zero in the plane modulo p, each given by a direction
export const directions = (p) => [[0, 1], ...Array.from({ length: p }, (_, k) => [1, k])];
export const onLine = ([a, b], [x, y], p) => (a * y - b * x) % p === 0;
export const covered = (dirs, p) => { let n = 0; for (let x = 0; x < p; x++) for (let y = 0; y < p; y++) n += dirs.some((d) => onLine(d, [x, y], p)); return n; };

export const seven = [373 ** 2, 289 ** 2, 565 ** 2, 360721, 425 ** 2, 23 ** 2, 205 ** 2, 527 ** 2, 222121];
