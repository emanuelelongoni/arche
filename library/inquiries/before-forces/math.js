// The mathematics behind the pieces, without a page, so that check.mjs can test it.
export const range = (n) => Array.from({ length: n }, (_, i) => i);

/** The afternoon on the river, seen from the bank: kilometres down the river after t hours. The hat falls at t = 0. */
export const flow = 4, row = 8;
export const boat = (t) => (t <= 0.25 ? (flow - row) * t : (flow - row) * 0.25 + (flow + row) * (t - 0.25));
export const hat = (t) => flow * t;
/** How fast the teller moves along the bank at the time t, and where he is. */
export const teller = { bank: () => 0, water: hat, boat };

/** Four walkers: start and velocity. The last one is chosen by the reader. */
const all = { A: [[0, 0], [4, 8]], B: [[16, -8], [-4, 12]], C: [[-8, 4], [12, 4]] };
export const roadD = [[42, -21], [-10, 15]];
export const walkers = (k, q) => ({ ...all, D: [[roadD[0][0] + k * roadD[1][0], roadD[0][1] + k * roadD[1][1]], [q * roadD[1][0], q * roadD[1][1]]] });
export const at = ([p, v], t) => [p[0] + v[0] * t, p[1] + v[1] * t];
/** The times at which two walkers pass the crossing of their roads. */
export function crossing([p, v], [q, w]) {
  const d = v[0] * w[1] - v[1] * w[0], x = q[0] - p[0], y = q[1] - p[1];
  return [(x * w[1] - y * w[0]) / d, (x * v[1] - y * v[0]) / d];
}

/** Ants: places in centimetres and directions. The points run straight on; the ants are the points in order. */
export const points = (ants, t) => ants.map(([a, d]) => a + d * t);
export const ordered = (ants, t) => points(ants, t).sort((a, b) => a - b);

/** Three balls with the masses 1, m, 1: the angle of the corner. */
export const angle = (a, b, c) => Math.acos(Math.sqrt((a * c) / ((a + b) * (b + c))));
/** The straight ray passes the tip at the distance 1. It crosses the walls at the angles k·alpha that lie between aim - 90° and aim + 90°. */
export const hits = (alpha, aim) => { let n = 0; for (let k = Math.floor((aim - Math.PI / 2) / alpha) - 1; k * alpha < aim + Math.PI / 2; k++) if (k * alpha > aim - Math.PI / 2) n++; return n; };
export const fold = (phi, alpha) => { const r = ((phi % (2 * alpha)) + 2 * alpha) % (2 * alpha); return r <= alpha ? r : 2 * alpha - r; };
/** The places of the balls for the point at the distance r and the angle th in the corner of 1, m, 1. The middle of mass is 0. */
export function balls(m, r, th) {
  const s = [1, Math.sqrt(m), 1], n = [-1, 1 / s[1], 0], l = Math.hypot(...n), a = n.map((v) => v / l);
  // along the wall x1 = x2, perpendicular to (√m1, √m2, √m3)
  const b = [s[1] * a[2] - s[2] * a[1], s[2] * a[0] - s[0] * a[2], s[0] * a[1] - s[1] * a[0]], k = Math.hypot(...b), sign = b[2] / s[2] > b[0] / s[0] ? 1 : -1;
  return range(3).map((i) => (r * (Math.cos(th) * sign * b[i] / k + Math.sin(th) * a[i])) / s[i]);
}

/** Best times of men over 2000 metres, in seconds (December 2026). */
export const crews = [[1, 390.74], [2, 368.5], [4, 337.86], [8, 317.75]];
/** For the exponent e: the times c·n^(-e) with the best c for the crews with 2, 4 and 8, and the largest miss as a share. */
export function crewLine(e) {
  const l = crews.slice(1).map(([n, t]) => Math.log(t) + e * Math.log(n)), c = (Math.max(...l) + Math.min(...l)) / 2;
  return { c: Math.exp(c), miss: Math.exp((Math.max(...l) - Math.min(...l)) / 2) - 1 };
}

/** Velocities one after the other, in a world with the number K. */
export const plus = (v, w, K) => (Math.abs(1 + K * v * w) < 1e-9 ? NaN : (v + w) / (1 + K * v * w));
