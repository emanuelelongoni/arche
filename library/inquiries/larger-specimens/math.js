// The mathematics behind the pieces, without a page, so that check.mjs can test it.

// ---- The cube: a turn is a list of three rows
const pm = [-1, 1];
export const times = (A, B) => A.map((r) => [0, 1, 2].map((j) => r[0] * B[0][j] + r[1] * B[1][j] + r[2] * B[2][j]));
export const move = (A, p) => A.map((r) => r[0] * p[0] + r[1] * p[1] + r[2] * p[2]);
export const still = [[1, 0, 0], [0, 1, 0], [0, 0, 1]];
export const turns = {
  quarter: [[0, 0, 1], [0, 1, 0], [-1, 0, 0]],
  half: [[1, 0, 0], [0, -1, 0], [0, 0, -1]],
  third: [[0, 0, 1], [1, 0, 0], [0, 1, 0]],
  edge: [[0, 1, 0], [1, 0, 0], [0, 0, -1]],
};
const both = (l) => l.map((p) => [p, p.map((x) => -x)]);
const corners = pm.flatMap((x) => pm.flatMap((y) => pm.map((z) => [x, y, z])));
const edges = [0, 1, 2].flatMap((k) => pm.flatMap((u) => pm.map((v) => [0, 1, 2].map((i) => (i === k ? 0 : i === (k + 1) % 3 ? u : v)))));
const faces = [[1, 0, 0], [-1, 0, 0], [0, 1, 0], [0, -1, 0], [0, 0, 1], [0, 0, -1]];
/** Each thing is given by the points that belong to it. */
export const pictures = {
  axes: both([[1, 0, 0], [0, 1, 0], [0, 0, 1]]),
  diagonals: both([[1, 1, 1], [-1, 1, 1], [1, -1, 1], [1, 1, -1]]),
  faces: faces.map((p) => [p]),
  corners: corners.map((p) => [p]),
  edges: edges.map((p) => [p]),
  short: faces.flatMap((f) => pm.map((s) => { const k = f.findIndex(Boolean), q = (t) => [0, 1, 2].map((i) => (i === k ? f[k] : i === (k + 1) % 3 ? t / 2 : (s * t) / 2)); return [q(1), q(-1)]; })),
};
const same = (a, b) => a.length === b.length && a.every((p) => b.some((q) => p.every((x, i) => Math.abs(x - q[i]) < 1e-9)));
/** Where the thing i goes. */
export const goes = (things, A) => things.map((t) => things.findIndex((u) => same(u, t.map((p) => move(A, p)))));
export const group = (gens, mul, key = JSON.stringify, one) => {
  const seen = new Map([[key(one), one]]), list = [one];
  for (const x of list) for (const g of gens) { const y = mul(g, x); if (!seen.has(key(y))) seen.set(key(y), y), list.push(y); }
  return list;
};

// ---- Wheels
const gcd = (a, b) => (b ? gcd(b, a % b) : a);
export const lcm = (l) => l.reduce((a, b) => (a * b) / gcd(a, b), 1);
/** The least number of teeth for a clock with m hours. */
export const teeth = (m) => { let s = 0; for (let p = 2; m > 1; p++) { let q = 1; while (m % p === 0) (m /= p), (q *= p); if (q > 1) s += q; } return s; };

/** A point of space on the paper, seen from the right, from above and from the front. */
export const flat = ([x, y, z], [cx, cy], k, [ex, ey, ez] = [1, 1, 1]) => [cx + k * (0.94 * x * ex - 0.42 * z * ez), cy + k * (-0.97 * y * ey + 0.24 * x * ex + 0.3 * z * ez)];
/** The same points, pushed apart until no two are closer than d. */
export const apart = (points, d = 40) => {
  let at = points;
  for (let round = 0; round < 500; round++) {
    const push = at.map((p, i) => at.reduce(([x, y], q, j) => { const e = [p[0] - q[0], p[1] - q[1]], h = Math.hypot(...e); return i === j || h >= d || !h ? [x, y] : [x + (e[0] / h) * (d + 0.1 - h) / 2, y + (e[1] / h) * (d + 0.1 - h) / 2]; }, [0, 0]));
    if (push.every(([x, y]) => !x && !y)) break;
    at = at.map((p, i) => [p[0] + push[i][0], p[1] + push[i][1]]);
  }
  return at;
};

// ---- The brick: each half turn as a rearrangement of six things
export const brick = {
  x: { faces: [0, 1, 3, 2, 5, 4], other: [1, 0, 3, 2, 4, 5] },
  y: { faces: [1, 0, 2, 3, 5, 4], other: [2, 3, 0, 1, 4, 5] },
  z: { faces: [1, 0, 3, 2, 4, 5], other: [3, 2, 1, 0, 4, 5] },
};

// ---- Seven people, seven committees
export const committees = [[2, 4, 6], [1, 4, 5], [3, 4, 7], [1, 2, 3], [2, 5, 7], [1, 6, 7], [3, 5, 6]];
export const sums = (x) => committees.map((c) => c.reduce((s, i) => s + x[i - 1], 0));
export const secrets = (s) => { const all = s.reduce((a, b) => a + b, 0) / 3; return x7.map((i) => (committees.reduce((a, c, k) => a + (c.includes(i) ? s[k] : 0), 0) - all) / 2); };
const x7 = [1, 2, 3, 4, 5, 6, 7];

// ---- Two drums: the corners of the seven triangles, first the one with the right angle
export const drums = [
  [[[0, 0], [1, 0], [0, 1]], [[-1, 1], [-1, 0], [0, 1]], [[0, 0], [-1, 0], [0, 1]], [[0, 0], [1, 0], [0, -1]], [[-1, 1], [-1, 2], [-2, 1]], [[-2, 0], [-1, 0], [-2, 1]], [[-1, 1], [-1, 0], [-2, 1]]],
  [[[0, 0], [1, 0], [0, 1]], [[1, 1], [1, 2], [0, 1]], [[1, 1], [1, 0], [0, 1]], [[1, 1], [1, 0], [2, 1]], [[-1, -1], [-1, 0], [0, -1]], [[0, 0], [1, 0], [0, -1]], [[0, 0], [-1, 0], [0, -1]]],
];
/** The two corners that belong to the side. */
export const sides = { a: [1, 2], b: [0, 2], c: [0, 1] };
/** The triangle on the other side, or the same one at the rim. */
export const step = (drum, s, i) => {
  const [p, q] = sides[s].map((k) => `${drums[drum][i][k]}`), j = drums[drum].findIndex((t, k) => k !== i && sides[s].every((c, e) => `${t[c]}` === [p, q][e]));
  return j < 0 ? i : j;
};
/** White is 1, black is -1, and neighbours differ. */
export const colours = [0, 1].map((d) => {
  const c = Array(7).fill(0), list = [2];
  c[2] = 1;
  for (const i of list) for (const s of "abc") { const j = step(d, s, i); if (!c[j]) (c[j] = -c[i]), list.push(j); }
  return c;
});

// ---- Tones on squared paper with n steps on each leg
/** The points inside a drum. */
export const inside = (drum, n) => {
  const angle = new Map();
  for (const [r, p, q] of drums[drum]) for (let a = 0; a <= n; a++) for (let b = 0; a + b <= n; b++) {
    const k = [0, 1].map((e) => r[e] * n + (p[e] - r[e]) * a + (q[e] - r[e]) * b).join(), edge = (a === 0) + (b === 0) + (a + b === n);
    angle.set(k, (angle.get(k) ?? 0) + (edge === 0 ? 8 : edge === 1 ? 4 : a + b === 0 ? 2 : 1));
  }
  return [...angle].filter(([, v]) => v === 8).map(([k]) => k);
};
/** Numbers and vectors of a symmetric table, by turning two axes at a time (Jacobi). */
export const spectrum = (A) => {
  const n = A.length, a = A.map((r) => Float64Array.from(r)), v = a.map((_, i) => Float64Array.from({ length: n }, (_, j) => +(i === j)));
  for (let round = 0; round < 40; round++) {
    let off = 0;
    for (let p = 0; p < n; p++) for (let q = p + 1; q < n; q++) {
      if (Math.abs(a[p][q]) < 1e-13) continue;
      off += a[p][q] ** 2;
      const h = (a[q][q] - a[p][p]) / (2 * a[p][q]), t = (h >= 0 ? 1 : -1) / (Math.abs(h) + Math.sqrt(h * h + 1)), c = 1 / Math.sqrt(t * t + 1), s = t * c;
      for (let k = 0; k < n; k++) { const x = a[k][p], y = a[k][q]; (a[k][p] = c * x - s * y), (a[k][q] = s * x + c * y); }
      for (let k = 0; k < n; k++) { const x = a[p][k], y = a[q][k]; (a[p][k] = c * x - s * y), (a[q][k] = s * x + c * y); }
      for (let k = 0; k < n; k++) { const x = v[p][k], y = v[q][k]; (v[p][k] = c * x - s * y), (v[q][k] = s * x + c * y); }
    }
    if (off < 1e-20) break;
  }
  return a.map((r, i) => [r[i], v[i]]).sort((x, y) => x[0] - y[0]);
};
/** The first tones, each with the heights at the points inside. */
export const tones = (drum, n, many) => {
  const pts = inside(drum, n), at = new Map(pts.map((k, i) => [k, i]));
  const A = pts.map((k, i) => { const r = Array(pts.length).fill(0), [x, y] = k.split(",").map(Number); r[i] = 4; for (const [u, w] of [[1, 0], [-1, 0], [0, 1], [0, -1]]) { const j = at.get(`${x + u},${y + w}`); if (j !== undefined) r[j] = -1; } return r; });
  return spectrum(A).slice(0, many).map(([l, v]) => ({ tone: l * n * n, height: (x, y) => (at.has(`${x},${y}`) ? v[at.get(`${x},${y}`)] : 0) }));
};
/** The seven heights on one triangle: a function of the steps along the two legs. */
export const folded = (drum, n, height) => drums[drum].map(([r, p, q]) => (a, b) => height(...[0, 1].map((e) => r[e] * n + (p[e] - r[e]) * a + (q[e] - r[e]) * b)));
/** From the heights on the left drum the heights on the right one. */
export const mixed = (u) => committees.map((c, k) => (a, b) => c.reduce((s, i) => s + colours[0][i - 1] * u[i - 1](a, b), 0) * colours[1][k]);
