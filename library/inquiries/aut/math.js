// The mathematics behind the pieces, without a page, so that check.mjs can test it.

// ---- Networks of towns
/** A network of n towns that hangs together with n - 1 roads, each equally likely (the code of Prüfer). */
export const network = (n, rnd = Math.random) => {
  if (n === 1) return [];
  const code = Array.from({ length: n - 2 }, () => Math.floor(rnd() * n)), left = Array(n).fill(1), roads = [];
  code.forEach((c) => left[c]++);
  for (const c of code) { const leaf = left.indexOf(1); roads.push([leaf, c]); left[leaf]--; left[c]--; }
  roads.push(left.flatMap((d, i) => (d === 1 ? [i] : [])));
  return roads;
};
export const shapeOf5 = (roads) => ({ 4: "star", 2: "chain", 3: "fork" })[Math.max(...[0, 1, 2, 3, 4].map((t) => roads.filter((r) => r.includes(t)).length))];
/** The three shapes, as roads between places, and where the places are drawn. */
export const shapes5 = {
  star: { roads: [[0, 1], [0, 2], [0, 3], [0, 4]], at: [[320, 150], [140, 60], [500, 60], [140, 240], [500, 240]] },
  chain: { roads: [[0, 1], [1, 2], [2, 3], [3, 4]], at: [[70, 150], [195, 80], [320, 150], [445, 220], [570, 150]] },
  fork: { roads: [[0, 1], [0, 2], [0, 3], [3, 4]], at: [[260, 150], [90, 60], [90, 240], [420, 150], [570, 150]] },
};
/** The network that arises if the place i gets the name names[i]. */
export const named = (roads, names) => roads.map(([a, b]) => [names[a], names[b]].sort((x, y) => x - y).join("–")).sort().join(", ");

// ---- Symmetries of a drawing; lines is a list of pairs of the points 0, ..., n - 1
export const symmetries = (n, lines) => {
  const on = Array.from({ length: n }, () => Array(n).fill(false)), to = [];
  for (const [a, b] of lines) on[a][b] = on[b][a] = true;
  const deg = on.map((r) => r.filter(Boolean).length);
  let count = 0;
  const go = (i) => {
    if (i === n) return count++;
    for (let j = 0; j < n; j++) if (!to.includes(j) && deg[i] === deg[j] && to.every((t, k) => on[i][k] === on[j][t])) { to.push(j); go(i + 1); to.pop(); }
  };
  go(0);
  return count;
};
export const pairs = (n) => Array.from({ length: n }, (_, b) => Array.from({ length: b }, (_, a) => [a, b])).flat();
export const tossed = (n, rnd = Math.random) => pairs(n).filter(() => rnd() < 0.5);
/** With four points the numbers of lines at the points tell the shape. */
export const shapeOf4 = (lines) => [0, 1, 2, 3].map((t) => lines.filter((l) => l.includes(t)).length).sort().join("");
/** Ten of the eleven shapes. Two lines that do not meet are left out. */
export const ten = [[], [0], [0, 1], [0, 2, 5], [0, 1, 3], [0, 1, 2], [0, 2, 5, 3], [0, 1, 2, 3], [0, 1, 2, 3, 4], [0, 1, 2, 3, 4, 5]].map((s) => s.map((i) => pairs(4)[i]));

// ---- Tables with four letters
export const orders = (l) => (l.length ? l.flatMap((x, i) => orders([...l.slice(0, i), ...l.slice(i + 1)]).map((r) => [x, ...r])) : [[]]);
export const four = { clock: (x, y) => (x + y) % 4, rectangle: (x, y) => x ^ y };
/** The table with the letters 0 to 3, if the element x has the letter names[x]: a list of 16. */
export const tableOf = (kind, names) => {
  const out = Array(16);
  for (let x = 0; x < 4; x++) for (let y = 0; y < 4; y++) out[4 * names[x] + names[y]] = names[four[kind](x, y)];
  return out;
};

// ---- Coloured paper: a group is given by its moduli, an element by a list
export const papers = { "2": [2], "3": [3], "4": [4], "2×2": [2, 2], "5": [5] };
export const elements = (mods) => mods.reduce((l, m) => l.flatMap((e) => Array.from({ length: m }, (_, i) => [...e, i])), [[]]);
export const colour = (mods, a, b, x, y) => mods.reduce((s, m, i) => s * m + ((((x * a[i] + y * b[i]) % m) + m) % m), 0);
export const allUsed = (mods, a, b) => {
  const n = mods.reduce((s, m) => s * m, 1), seen = new Set();
  for (let x = 0; x < n; x++) for (let y = 0; y < n; y++) seen.add(colour(mods, a, b, x, y));
  return seen.size === n;
};
/** The pattern: which squares near the middle have its colour. */
export const pattern = (mods, a, b) => {
  const n = mods.reduce((s, m) => s * m, 1);
  return Array.from({ length: n * n }, (_, i) => (colour(mods, a, b, i % n, Math.floor(i / n)) ? 0 : 1)).join("");
};

// ---- Groups made of random rules
export const depth = { 2: 12, 3: 8 };
export const rules = (p, n, rnd = Math.random) => Array.from({ length: n }, () => Array.from({ length: n }, () => Math.floor(rnd() * p ** depth[p])));
/** The group that is left: the exponents e of its pieces Z/p^e, the largest first, without zeros. */
export const left = (p, given) => {
  const k = depth[p], q = p ** k, m = given.map((r) => [...r]), out = [], n = m.length;
  const val = (x) => { if (x === 0) return k; let v = 0; while (x % p === 0) { x /= p; v++; } return v; };
  const inverse = (u) => { for (let [a, b, s, t] = [u % q, q, 1, 0]; ;) { if (a === 1) return ((s % q) + q) % q; const d = Math.floor(b / a); [a, b, s, t] = [b - d * a, a, t - d * s, s]; } };
  for (let t = 0; t < n; t++) {
    let best = [k, t, t];
    for (let i = t; i < n; i++) for (let j = t; j < n; j++) { const v = val(m[i][j]); if (v < best[0]) best = [v, i, j]; }
    const [v, i, j] = best;
    out.push(v);
    if (v === k) continue;
    [m[t], m[i]] = [m[i], m[t]];
    for (const r of m) [r[t], r[j]] = [r[j], r[t]];
    const u = inverse(m[t][t] / p ** v);
    m[t] = m[t].map((x) => (x * u) % q);
    for (let a = t + 1; a < n; a++) { const c = m[a][t] / p ** v; m[a] = m[a].map((x, b) => (b < t ? 0 : (((x - c * m[t][b]) % q) + q) % q)); }
  }
  return out.filter((e) => e).sort((a, b) => b - a);
};
export const nameOf = (p, e) => (e.length ? e.map((x) => `ℤ/${p ** x}`).join(" × ") : "only 0");

// ---- All groups together
/** The number of symmetries of the product of all Z/p^e, for e in the list of positive exponents. Calculated with whole numbers, so it is exact
 * as long as the result is a safe integer; a larger one is rounded only at the end. */
export const symmetriesOf = (p, e) => {
  const P = BigInt(p);
  let power = 0, v = 1n;
  for (let i = 1; i <= Math.max(0, ...e); i++) power += e.filter((x) => x >= i).length ** 2;
  // each factor 1 - p^-j is (p^j - 1) / p^j
  for (const i of new Set(e)) for (let j = 1; j <= e.filter((x) => x === i).length; j++) (v *= P ** BigInt(j) - 1n), (power -= j);
  return Number(v * P ** BigInt(power));
};
export const partitions = (n, most = n) => (n === 0 ? [[]] : Array.from({ length: Math.min(n, most) }, (_, i) => Math.min(n, most) - i).flatMap((a) => partitions(n - a, a).map((r) => [a, ...r])));
/** The ways to write n as a sum of m whole numbers, the largest first. */
const pieces = (n, m, most = n) => (m === 0 ? (n === 0 ? [[]] : []) : Array.from({ length: Math.max(0, Math.min(n - m + 1, most)) }, (_, i) => Math.min(n - m + 1, most) - i).flatMap((a) => pieces(n - a, m - 1, a).map((r) => [a, ...r])));
/** The first k groups made of m cyclic pieces, the smallest first. */
export const madeOf = (m, k) => {
  if (m === 0) return [[]].slice(0, k);
  const out = [];
  for (let n = m; out.length < k; n++) out.push(...pieces(n, m));
  return out.slice(0, k);
};
