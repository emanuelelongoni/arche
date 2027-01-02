// What the pieces calculate and check.mjs tests. Complex numbers are pairs.
export const C = { add: ([a, b], [c, d]) => [a + c, b + d], sub: ([a, b], [c, d]) => [a - c, b - d], mul: ([a, b], [c, d]) => [a * c - b * d, a * d + b * c], conj: ([a, b]) => [a, -b], size: ([a, b]) => Math.hypot(a, b) };
export const div = (z, w) => { const n = w[0] ** 2 + w[1] ** 2, q = C.mul(z, C.conj(w)); return [q[0] / n, q[1] / n]; };

// ---- strings round two nails: l and r are turns counterclockwise, L and R clockwise
export const back = (c) => (c === c.toLowerCase() ? c.toUpperCase() : c.toLowerCase());
/** Pull the string tight: a turn and the same turn back, one right after the other, go away. */
export const tight = (word) => { const out = []; for (const c of word) out.length && out.at(-1) === back(c) ? out.pop() : out.push(c); return out.join(""); };
/** The string after a nail has been pulled out. */
export const pull = (word, nail) => tight([...word].filter((c) => c.toLowerCase() !== nail).join(""));
export const count = (word, nail) => [...word].reduce((n, c) => n + (c === nail ? 1 : c === nail.toUpperCase() ? -1 : 0), 0);
/** For each turn round the right nail, the turns round the left one so far. */
export const memory = (word) => { let n = 0, m = 0; for (const c of word) c === "l" ? n++ : c === "L" ? n-- : c === "r" ? (m += n) : (m -= n); return m; };

// ---- the cost of z^k on the way round the unit circle, from 1 to e^(it)
export const cost = (k, t) => (k === -1 ? [0, t] : [(Math.cos((k + 1) * t) - 1) / (k + 1), Math.sin((k + 1) * t) / (k + 1)]);

// ---- slopes at the roots
export const poly = (c, roots, x) => roots.reduce((p, r) => p * (x - r), c);
export const slope = (c, roots, i) => roots.reduce((p, r, j) => (j === i ? p : p * (roots[i] - r)), c);

// ---- results of a race with ties
const big = [[1n]];
const choose = (n, k) => { while (big.length <= n) { const r = big.at(-1); big.push(Array.from({ length: r.length + 1 }, (_, i) => (r[i - 1] ?? 0n) + (r[i] ?? 0n))); } return big[n][k]; };
export const races = (n) => { const a = [1n]; for (let m = 1; m <= n; m++) { let s = 0n; for (let k = 1; k <= m; k++) s += choose(m, k) * a[m - k]; a.push(s); } return a[n]; };
/** n!/2 times the sum over the poles log 2 + 2 pi i k with |k| at most `pairs`. */
export const guess = (n, pairs) => {
  let f = 0.5, s = Math.log(2) ** -(n + 1);
  for (let k = 1; k <= n; k++) f *= k;
  for (let k = 1; k <= pairs; k++) { const r = Math.hypot(Math.log(2), 2 * Math.PI * k), t = Math.atan2(2 * Math.PI * k, Math.log(2)); s += 2 * r ** -(n + 1) * Math.cos((n + 1) * t); }
  return f * s;
};

// ---- the shower: x'(t) = -k x(t - 1), and x = 1 up to the time 0
export const shower = (k, t) => { let s = 1; for (let j = 1; j <= Math.floor(t) + 1; j++) { let p = 1; for (let i = 1; i <= j; i++) p *= (-k * (t - j + 1)) / i; s += p; } return s; };
/** z + k e^(-z) at z = iy. */
export const border = (k, y) => [k * Math.cos(y), y - k * Math.sin(y)];

// ---- dots and polygons
const cross = (a, b, c) => (b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0]);
export const area = (P) => P.reduce((s, [x, y], i) => { const [u, v] = P[(i + 1) % P.length]; return s + (x * v - u * y) / 2; }, 0);
const on = (p, a, b) => cross(a, b, p) === 0 && Math.min(a[0], b[0]) <= p[0] && p[0] <= Math.max(a[0], b[0]) && Math.min(a[1], b[1]) <= p[1] && p[1] <= Math.max(a[1], b[1]);
const meet = (a, b, c, d) => on(a, c, d) || on(b, c, d) || on(c, a, b) || on(d, a, b) || (cross(a, b, c) > 0 !== cross(a, b, d) > 0 && cross(c, d, a) > 0 !== cross(c, d, b) > 0);
/** Does the border of the polygon meet itself only where neighbours touch? */
export const simple = (P) => {
  const n = P.length;
  for (let i = 0; i < n; i++) {
    const a = P[i], b = P[(i + 1) % n], c = P[(i + 2) % n];
    if ((a[0] === b[0] && a[1] === b[1]) || on(c, a, b) || on(a, b, c)) return false;
    for (let j = i + 2; j < n; j++) if (!(i === 0 && j === n - 1) && meet(a, b, P[j], P[(j + 1) % n])) return false;
  }
  return true;
};
/** Where the part inside begins at a dot, as an angle, and its share of a full turn. Counterclockwise polygons. */
export const share = (P, p) => {
  const n = P.length, ang = ([x, y]) => Math.atan2(y - p[1], x - p[0]);
  for (let i = 0; i < n; i++) if (P[i][0] === p[0] && P[i][1] === p[1]) { const from = ang(P[(i + 1) % n]); let d = (ang(P[(i + n - 1) % n]) - from) / (2 * Math.PI); d -= Math.floor(d); return { kind: "corner", from, part: d }; }
  for (let i = 0; i < n; i++) if (on(p, P[i], P[(i + 1) % n])) return { kind: "edge", from: ang(P[(i + 1) % n]), part: 0.5 };
  let inside = false;
  for (let i = 0; i < n; i++) { const [a, b] = P[i], [c, d] = P[(i + 1) % n]; if (b > p[1] !== d > p[1] && p[0] < a + ((p[1] - b) * (c - a)) / (d - b)) inside = !inside; }
  return inside ? { kind: "inside", from: 0, part: 1 } : null;
};
export const survey = (P, W, H) => {
  const out = [];
  for (let x = 0; x <= W; x++) for (let y = 0; y <= H; y++) { const s = share(P, [x, y]); if (s) out.push({ x, y, ...s }); }
  return { dots: out, inside: out.filter((d) => d.kind === "inside").length, border: out.filter((d) => d.kind !== "inside").length, sum: out.reduce((s, d) => s + d.part, 0) };
};
