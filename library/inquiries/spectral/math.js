// The mathematics of the pieces, without a page.
export const range = (n) => Array.from({ length: n }, (_, i) => i);
export const dot = (x, y) => x.reduce((s, a, i) => s + a * y[i], 0);
export const apply = (A, x) => A.map((r) => dot(r, x));

// the cloud
export const clouds = {
  long: [[-150, -70], [-105, -20], [-60, -55], [-20, 25], [30, -5], [70, 50], [110, 20], [125, 55]],
  round: [[-90, 10], [-60, -75], [15, -95], [85, -40], [80, 45], [10, 90], [-65, 70], [25, -5]],
  bent: [[-120, 70], [-95, 5], [-60, -45], [-10, -70], [45, -55], [85, -10], [105, 50], [50, 55]],
};
export const centred = (P) => {
  const c = [0, 1].map((k) => P.reduce((s, p) => s + p[k], 0) / P.length);
  return P.map((p) => [p[0] - c[0], p[1] - c[1]]);
};
export const spread = (P, a) => P.reduce((s, p) => s + (p[0] * Math.cos(a) + p[1] * Math.sin(a)) ** 2, 0);
/** The angle of the longest direction of centred points, from 0 to π. */
export const longest = (P) => {
  const s = (f) => P.reduce((t, p) => t + f(p), 0), a = 0.5 * Math.atan2(2 * s(([x, y]) => x * y), s(([x, y]) => x * x - y * y));
  return (a + Math.PI) % Math.PI;
};

// turning away
export const beside = (A) => A.reduce((s, r, i) => s + r.reduce((t, x, j) => t + (i === j ? 0 : x * x), 0), 0);
/** Turn the directions p and q in their plane so that the entry between them becomes 0. */
export const turnAway = (A, p, q) => {
  if (A[p][q] === 0) return A;
  const h = (A[q][q] - A[p][p]) / (2 * A[p][q]), t = (h < 0 ? -1 : 1) / (Math.abs(h) + Math.hypot(h, 1)), c = 1 / Math.hypot(t, 1), s = t * c;
  const B = A.map((r) => r.map((x, j) => (j === p ? c * r[p] - s * r[q] : j === q ? s * r[p] + c * r[q] : x)));
  const C = B.map((r, i) => (i === p ? r.map((_, j) => c * B[p][j] - s * B[q][j]) : i === q ? r.map((_, j) => s * B[p][j] + c * B[q][j]) : [...r]));
  C[p][q] = C[q][p] = 0;
  return C;
};
export const largest = (A) => {
  let best = [0, 1];
  A.forEach((r, i) => r.forEach((x, j) => i < j && Math.abs(x) > Math.abs(A[best[0]][best[1]]) && (best = [i, j])));
  return best;
};
/** The numbers of a symmetrical table, the largest first. */
export const numbers = (A) => {
  let B = A;
  for (let k = 0; k < 60 * A.length ** 2 && A.length > 1 && beside(B) > 1e-22; k++) B = turnAway(B, ...largest(B));
  return B.map((r, i) => r[i]).sort((a, b) => b - a);
};
export const tables = {
  first: [[2, 5, -3, 1], [5, -1, 4, 2], [-3, 4, 3, -6], [1, 2, -6, -3]],
  ones: [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]],
  path: [[0, 1, 0, 0], [1, 0, 1, 0], [0, 1, 0, 1], [0, 0, 1, 0]],
};

// the thrown book: thickness, width, height; the axes in the order of growing J
const [thick, wide, high] = [3, 16, 24];
export const J = [thick ** 2 + wide ** 2, thick ** 2 + high ** 2, wide ** 2 + high ** 2].map((x) => x / 12);
export const energy = (L) => L.reduce((s, l, i) => s + (l * l) / J[i], 0);
const push = ([a, b, c]) => { const w = [a / J[0], b / J[1], c / J[2]]; return [b * w[2] - c * w[1], c * w[0] - a * w[2], a * w[1] - b * w[0]]; };
/** The way of the spin seen from the book, as points on the ball, until it has come round once (or a long time). */
export const way = (start) => {
  const add = (x, y, h) => x.map((a, i) => a + h * y[i]), out = [start];
  let L = start, far = 0;
  for (let k = 0; k < 6000; k++) {
    const s = push(L), v = Math.hypot(...s);
    if (v < 1e-7) break;
    const h = 0.012 / v, a = s, b = push(add(L, a, h / 2)), c = push(add(L, b, h / 2)), d = push(add(L, c, h));
    L = L.map((x, i) => x + (h * (a[i] + 2 * b[i] + 2 * c[i] + d[i])) / 6);
    const n = Math.hypot(...L);
    L = L.map((x) => x / n);
    out.push(L);
    const back = Math.hypot(...L.map((x, i) => x - start[i]));
    far = Math.max(far, back);
    if (k > 3 && back < 0.0125 && far > 0.02) break;
  }
  return out;
};
export const angle = (x, y) => (Math.acos(Math.max(-1, Math.min(1, dot(x, y)))) * 180) / Math.PI;

// nets as tables
export const net = (n, lines) => { const A = range(n).map(() => Array(n).fill(0)); for (const [a, b] of lines) A[a][b] = A[b][a] = 1; return A; };
export const common = (A, i, j) => range(A.length).filter((k) => A[i][k] && A[j][k]).length;
export const windmill = (n) => range((n - 1) / 2).flatMap((k) => [[0, 2 * k + 1], [0, 2 * k + 2], [2 * k + 1, 2 * k + 2]]);

// the cube
export const cube = (n) => range(2 ** n).map((a) => range(n).map((k) => a ^ (1 << k)));
export const signed = (n) => {
  if (n === 1) return [[0, 1], [1, 0]];
  const A = signed(n - 1), m = A.length;
  return [...A.map((r, i) => [...r, ...range(m).map((j) => +(i === j))]), ...A.map((r, i) => [...range(m).map((j) => +(i === j)), ...r.map((x) => -x)])];
};
export const near = (n, chosen) => cube(n).map((l, a) => (chosen[a] ? l.filter((b) => chosen[b]).length : 0));

// a net draws itself
const grid = (a, b) => ({ n: a * b, lines: range(a * b).flatMap((k) => [...(k % b < b - 1 ? [[k, k + 1]] : []), ...(k + b < a * b ? [[k, k + b]] : [])]) });
const clump = (from, n, step) => range(n).flatMap((i) => range(n).filter((j) => i < j && (i * step + j) % 7).map((j) => [from + i, from + j]));
export const nets = {
  grid: { name: "Net one", ...grid(4, 7) },
  ring: { name: "Net two", n: 20, lines: range(20).flatMap((k) => [[k, (k + 1) % 20], [k, (k + 2) % 20]]) },
  halves: { name: "Net three", n: 20, lines: [...clump(0, 10, 1), ...clump(10, 10, 2), [3, 14], [7, 18]] },
  ball: { name: "Net four", n: 20, lines: [...range(5).flatMap((k) => [[k, (k + 1) % 5], [k, 5 + k], [5 + k, 10 + k], [5 + k, 10 + ((k + 4) % 5)], [10 + k, 15 + k], [15 + k, 15 + ((k + 1) % 5)]])] },
};
export const laplace = (G) => { const A = net(G.n, G.lines); return A.map((r, i) => r.map((x, j) => (i === j ? r.reduce((s, y) => s + y, 0) : -x))); };
const scale = (x, y) => {
  // centre in the middle, the second perpendicular to the first, both of length 1
  const mid = (v) => { const m = v.reduce((s, a) => s + a, 0) / v.length; return v.map((a) => a - m); }, unit = (v) => { const l = Math.hypot(...v); return v.map((a) => a / l); };
  const p = unit(mid(x)), q = mid(y), d = dot(p, q);
  return [p, unit(q.map((a, i) => a - d * p[i]))];
};
export const scatter = (n, seed = 7) => { let s = seed; const rnd = () => (s = (s * 48271) % 2147483647) / 2147483647 - 0.5; range(5).forEach(rnd); return scale(range(n).map(rnd), range(n).map(rnd)); };
export const step = (L, [x, y]) => {
  const h = 1 / (2 * Math.max(...L.map((r, i) => r[i]))), go = (v) => { const w = apply(L, v); return v.map((a, i) => a - h * w[i]); };
  return scale(go(x), go(y));
};
export const lengths = (L, [x, y]) => dot(x, apply(L, x)) + dot(y, apply(L, y));

// a touch: the eighth roots of ε, and the path with eight points, touched in two corners
export const roots = (e) => (e ? range(8).map((k) => [e ** (1 / 8) * Math.cos((k * Math.PI) / 4), e ** (1 / 8) * Math.sin((k * Math.PI) / 4)]) : [[0, 0]]);
export const pathTable = (n, e = 0) => { const A = net(n, range(n - 1).map((i) => [i, i + 1])); A[0][n - 1] += e; A[n - 1][0] += e; return A; };
