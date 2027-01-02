// The mathematics of the pieces.

// The knight on the keys
export const keys = [1, 2, 3, 4, 5, 6, 7, 8, 9, 0];
const place = { 1: [0, 0], 2: [1, 0], 3: [2, 0], 4: [0, 1], 5: [1, 1], 6: [2, 1], 7: [0, 2], 8: [1, 2], 9: [2, 2], 0: [1, 3] };
export const where = (k) => place[k];
export const jumps = (k) => keys.filter((l) => { const [a, b] = place[k], [c, d] = place[l]; return Math.abs((a - c) * (b - d)) === 2; });
export const counts = (n) => { let v = Object.fromEntries(keys.map((k) => [k, 1])); const out = []; for (let i = 0; i < n; i++) { out.push(keys.reduce((s, k) => s + v[k], 0)); v = Object.fromEntries(keys.map((k) => [k, jumps(k).reduce((s, l) => s + v[l], 0)])); } return out; };

/** The shortest rule for the signs s modulo 2: { L, c } with s[m] = c[1] s[m-1] + ... + c[L] s[m-L]. Berlekamp and Massey. */
export function shortest(s) {
  let c = [1], b = [1], L = 0, m = 1;
  for (let n = 0; n < s.length; n++) {
    let d = s[n];
    for (let i = 1; i <= L; i++) d ^= (c[i] || 0) & s[n - i];
    if (!d) { m++; continue; }
    const t = [...c];
    for (let i = 0; i < b.length; i++) c[i + m] = (c[i + m] || 0) ^ b[i];
    for (let i = 0; i < c.length; i++) c[i] ||= 0;
    if (2 * L <= n) (L = n + 1 - L), (b = t), (m = 1); else m++;
  }
  return { L, c: Array.from({ length: L + 1 }, (_, i) => c[i] || 0) };
}
export const goOn = (s, { L, c }, n) => { const a = [...s]; for (let k = 0; k < n; k++) { let x = 0; for (let i = 1; i <= L; i++) x ^= c[i] & a[a.length - i]; a.push(x); } return a.slice(s.length); };
export const spoken = ({ L, c }) => {
  if (!L) return "The shortest rule has the length $0$: everything is $0$.";
  const back = c.map((x, i) => (x ? i : 0)).filter(Boolean), l = back.map((i) => `$${i}$`);
  const names = l.length === 1 ? l[0] : `${l.slice(0, -1).join(", ")} and ${l.at(-1)}`;
  const what = !back.length ? "each further sign is $0$" : back.length === 1 ? `each sign is equal to the one $${back[0]}$ ${back[0] === 1 ? "place" : "places"} before` : `each sign is the sum of those ${names} places before`;
  return `The shortest rule has the length $${L}$: ${what}. ${2 * L <= 8 ? "No other rule of this length fits." : "Other rules of this length fit too."}`;
};

// Walks and loops on n points: the first thing that happens, and the exchange
export const nets = [
  { n: 5, walk: [0, 3, 2, 4], loops: [[1, 2]] },
  { n: 5, walk: [0, 1, 2, 1, 4], loops: [[3]] },
  { n: 5, walk: [0, 1, 2, 3], loops: [[0, 4]] },
  { n: 5, walk: [1, 0, 0], loops: [[2, 3, 4]] },
  { n: 6, walk: [5, 0, 2, 4, 3], loops: [[1, 3]] },
];
export function happens({ walk, loops }) {
  for (let i = 0; i < walk.length; i++) {
    const p = walk[i], l = loops.findIndex((x) => x.includes(p)), j = walk.indexOf(p);
    if (l >= 0) return { at: p, i, loop: l };
    if (j < i) return { at: p, i, from: j };
  }
  return null;
}
export function exchange(net) {
  const h = happens(net), { walk, loops } = net;
  if (h.loop !== undefined) {
    const l = loops[h.loop], k = l.indexOf(h.at), round = [...l.slice(k), ...l.slice(0, k), h.at];
    return { ...net, walk: [...walk.slice(0, h.i), ...round, ...walk.slice(h.i + 1)], loops: loops.filter((_, j) => j !== h.loop) };
  }
  return { ...net, walk: [...walk.slice(0, h.from), ...walk.slice(h.i)], loops: [...loops, walk.slice(h.from, h.i)] };
}
export const arrows = ({ walk, loops }) => [...walk.slice(1).map((q, i) => [walk[i], q]), ...loops.flatMap((l) => l.map((p, i) => [p, l[(i + 1) % l.length]]))];

// The cube: faces 0 top, 1 to 4 round about, 5 bottom
export const opposite = [5, 3, 4, 1, 2, 0];
export const stepCube = (v) => v.map((_, i) => v.reduce((s, x, j) => s + (j === i || j === opposite[i] ? 0 : x), 0) / 4);
export const partsCube = (v) => { const a = stepCube(v), b = stepCube(a); return [v.map((_, i) => (2 * b[i] + a[i]) / 3), v.map((x, i) => x + a[i] - 2 * b[i]), v.map((_, i) => (4 / 3) * (b[i] - a[i]))]; };

// The signed sum over all orders
export const times = (A, B) => A.map((r) => B[0].map((_, j) => r.reduce((s, x, k) => s + x * B[k][j], 0)));
export const plus = (A, B, f = 1) => A.map((r, i) => r.map((x, j) => x + f * B[i][j]));
export const zero = (n) => Array.from({ length: n }, () => Array(n).fill(0));
/** By sorting the orders by their first table; `memo` runs over the sets of tables. */
export function allOrders(T) {
  const n = T[0].length, memo = new Map();
  const sum = (set) => {
    if (set.length === 1) return T[set[0]];
    const key = set.join();
    if (!memo.has(key)) memo.set(key, set.reduce((S, i, k) => plus(S, times(T[i], sum(set.filter((j) => j !== i))), k % 2 ? -1 : 1), zero(n)));
    return memo.get(key);
  };
  return sum(T.map((_, i) => i));
}

// A zero below each place
export const choose = (r, k) => { let c = 1; for (let i = 0; i < k; i++) c = (c * (r - i)) / (i + 1); return c; };
export const fill = (even) => { const a = []; even.forEach((e, k) => { a[2 * k] = e; let s = 0; for (let i = 0; i <= k; i++) s += (-1) ** (k + 1 - i) * choose(k + 1, i) * a[k + i]; a[2 * k + 1] = 0 - s; }); return a; };
export const rows = (a, n) => { const out = [a]; for (let r = 1; r <= n; r++) out.push(out[r - 1].slice(1).map((x, i) => x - out[r - 1][i])); return out; };
