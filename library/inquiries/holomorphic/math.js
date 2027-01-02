// What the pieces calculate and check.mjs tests. Complex numbers are pairs.
export const C = { add: ([a, b], [c, d]) => [a + c, b + d], sub: ([a, b], [c, d]) => [a - c, b - d], mul: ([a, b], [c, d]) => [a * c - b * d, a * d + b * c], conj: ([a, b]) => [a, -b], size: ([a, b]) => Math.hypot(a, b) };
export const div = (z, w) => { const n = w[0] ** 2 + w[1] ** 2, q = C.mul(z, C.conj(w)); return [q[0] / n, q[1] / n]; };

// ---- the stiff net, M by N meshes; knot (j, k) belongs to j + ik
export const M = 3, N = 3;
/** The fourth knot of a mesh: c = a - i(d - b). */
export const fourth = (a, b, d) => C.sub(a, C.mul([0, 1], C.sub(d, b)));
/** All knots from the free ones: edge[j][0] and edge[0][k]. */
export const fill = (low, left) => {
  const F = Array.from({ length: low.length }, () => Array(left.length));
  low.forEach((p, j) => (F[j][0] = p)), left.forEach((p, k) => (F[0][k] = p));
  for (let j = 1; j < low.length; j++) for (let k = 1; k < left.length; k++) F[j][k] = fourth(F[j - 1][k - 1], F[j][k - 1], F[j - 1][k]);
  return F;
};

// ---- the cost of meshes
const pw = (n) => (z) => { let p = [1, 0]; for (let i = 0; i < n; i++) p = C.mul(p, z); return p; };
export const fields = {
  mirror: { name: "$\\bar z$", f: C.conj },
  square: { name: "$z^2$", f: pw(2) },
  cube: { name: "$z^3$", f: pw(3) },
  size: { name: "$|z|^2$", f: ([x, y]) => [x * x + y * y, 0] },
};
const half = (f, p, q) => { const v = C.add(f(p), f(q)); return C.mul([v[0] / 2, v[1] / 2], C.sub(q, p)); };
export const walk = (f, points) => points.reduce((s, p, i) => C.add(s, half(f, p, points[(i + 1) % points.length])), [0, 0]);
export const mesh = (f, x, y) => walk(f, [[x, y], [x + 1, y], [x + 1, y + 1], [x, y + 1]]);
/** The steps along the border of a set of meshes, given as "x,y". */
export const border = (land) => {
  const out = [];
  for (const m of land) { const [x, y] = m.split(",").map(Number); for (const [dx, dy, p, q] of [[0, -1, [x, y], [x + 1, y]], [1, 0, [x + 1, y], [x + 1, y + 1]], [0, 1, [x + 1, y + 1], [x, y + 1]], [-1, 0, [x, y + 1], [x, y]]]) if (!land.has(`${x + dx},${y + dy}`)) out.push([p, q]); }
  return out;
};
export const around = (f, land) => border(land).reduce((s, [p, q]) => C.add(s, half(f, p, q)), [0, 0]);

// ---- a step to the side
const exp = ([x, y]) => [Math.exp(x) * Math.cos(y), Math.exp(x) * Math.sin(y)];
const sin = ([x, y]) => [Math.sin(x) * Math.cosh(y), Math.cos(x) * Math.sinh(y)];
export const curves = {
  exp: { name: "$e^x$ at $x = 1$", f: exp, x: 1, slope: Math.E },
  sin: { name: "$\\sin x$ at $x = 1$", f: sin, x: 1, slope: Math.cos(1) },
  bell: { name: "$\\frac1{1 + x^2}$ at $x = 2$", f: (z) => div([1, 0], C.add([1, 0], C.mul(z, z))), x: 2, slope: -4 / 25 },
};
export const usual = ({ f, x }, h) => (f([x + h, 0])[0] - f([x, 0])[0]) / h;
export const aside = ({ f, x }, h) => f([x, h])[1] / h;
/** How many digits after the point agree, at most 15. */
export const right = (v, w) => { const a = v.toFixed(15), b = w.toFixed(15); let i = 0; while (i < a.length && a[i] === b[i]) i++; const dot = b.indexOf("."); return i <= dot ? 0 : i - dot - 1; };

// ---- corners
/** The distance from the tip at which the line of the value c passes in the direction t. */
export const level = (c, beta, t) => { const k = Math.PI / beta; return (c / Math.sin(k * t)) ** (1 / k); };
export const steep = (beta, r) => (Math.PI / beta) * r ** (Math.PI / beta - 1);

// ---- the river: F(z) = z + 1/z outside the disc |z| <= 1
export const river = (z) => C.add(z, div([1, 0], z));
export const speed = (z) => C.size(C.sub([1, 0], div([1, 0], C.mul(z, z))));
/** The height y > 0 over x of the line on which the imaginary part of F is c > 0. */
export const stream = (c, x) => { let lo = Math.sqrt(Math.max(0, 1 - x * x)), hi = c + 2; for (let i = 0; i < 60; i++) { const y = (lo + hi) / 2; if (y - y / (x * x + y * y) < c) lo = y; else hi = y; } return (lo + hi) / 2; };

// ---- whole values
/** The natural logarithm of 2 e^{2an} / binom(2n, n). */
export const bound = (a, n) => { let l = Math.log(2) + 2 * a * n; for (let k = 1; k <= n; k++) l -= Math.log((n + k) / k); return l; };
/** From this n on the bound stays below 1, or 0 if it does not before the end. */
export const settled = (a, end) => { let n = end; while (n > 0 && bound(a, n) < 0) n--; return n === end ? 0 : n + 1; };

// ---- the edge
export const spikes = (r, t) => { let x = 0, y = 0; for (let n = 0, p = 1; n < 40; n++, p *= 2) { const s = r ** p; if (s < 1e-6) break; const u = 2 * Math.PI * ((p * t) % 1); (x += s * Math.cos(u)), (y += s * Math.sin(u)); } return Math.hypot(x, y); };

// ---- the mirror image on an arc, approximated by polynomials of degree d
export const arc = (gap, n = 241) => Array.from({ length: n }, (_, i) => { const t = gap / 2 + ((2 * Math.PI - gap) * i) / (n - 1); return [Math.cos(t), Math.sin(t)]; });
/** Least squares with weights, and again with more weight where the error was large (Lawson). The best of all is kept; 0 is the first. */
export const fit = (gap, d, rounds = 50, n = 241) => {
  const z = arc(gap, n), N = z.length;
  let best = { z, p: z.map(() => [0, 0]), error: 1 };
  if (gap === 0) return best;
  const zr = Float64Array.from(z, (a) => a[0]), zi = Float64Array.from(z, (a) => a[1]);
  let w = new Float64Array(N).fill(1 / N);
  const less = (v, e) => { let a = 0, b = 0; for (let i = 0; i < N; i++) (a += w[i] * (e[0][i] * v[0][i] + e[1][i] * v[1][i])), (b += w[i] * (e[0][i] * v[1][i] - e[1][i] * v[0][i])); for (let i = 0; i < N; i++) (v[0][i] -= a * e[0][i] - b * e[1][i]), (v[1][i] -= a * e[1][i] + b * e[0][i]); };
  const unit = (v) => { let l = 0; for (let i = 0; i < N; i++) l += w[i] * (v[0][i] ** 2 + v[1][i] ** 2); l = Math.sqrt(l); for (let i = 0; i < N; i++) (v[0][i] /= l), (v[1][i] /= l); return v; };
  for (let r = 0; r < rounds; r++) {
    const q = [unit([new Float64Array(N).fill(1), new Float64Array(N)])], rest = [zr.slice(), zi.map((v) => -v)];
    less(rest, q[0]);
    for (let k = 1; k <= d; k++) { const [a, b] = q[k - 1], v = [a.map((x, i) => x * zr[i] - b[i] * zi[i]), a.map((x, i) => x * zi[i] + b[i] * zr[i])]; for (let t = 0; t < 2; t++) for (const e of q) less(v, e); q.push(unit(v)), less(rest, q[k]); }
    const size = rest[0].map((v, i) => Math.hypot(v, rest[1][i])), top = Math.max(...size);
    if (top < best.error) best = { z, p: z.map((a, i) => [a[0] - rest[0][i], -a[1] - rest[1][i]]), error: top };
    let all = 0; w = w.map((v, i) => { const x = Math.max(v * size[i], 1e-14); all += x; return x; }); w = w.map((v) => v / all);
    if (top < 1e-9) break;
  }
  return best;
};
