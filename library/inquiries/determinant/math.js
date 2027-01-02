// The mathematics behind the pieces, without a page, so that check.mjs can test it.

export const det2 = ([a, b], [c, d]) => a * d - b * c;
export const plus = (v, w, c = 1) => v.map((x, i) => x + c * w[i]);

/** The signed triangles from `o` to the sides of a closed walk, in order. */
export const triangles = (o, walk) => walk.map((p, i) => det2(plus(p, o, -1), plus(walk[(i + 1) % walk.length], o, -1)) / 2);
export const area = (walk) => triangles([0, 0], walk).reduce((a, b) => a + b, 0);
/** Do two sides of the walk meet that are not neighbours? */
export function meets(walk) {
  const n = walk.length;
  const side = (p, q, r) => Math.sign(det2(plus(q, p, -1), plus(r, p, -1)));
  const on = (p, q, r) => side(p, q, r) === 0 && Math.min(p[0], q[0]) <= r[0] && r[0] <= Math.max(p[0], q[0]) && Math.min(p[1], q[1]) <= r[1] && r[1] <= Math.max(p[1], q[1]);
  for (let i = 0; i < n; i++)
    for (let j = i + 1; j < n; j++) {
      const [a, b, c, d] = [walk[i], walk[(i + 1) % n], walk[j], walk[(j + 1) % n]];
      if (j === i + 1 || (i === 0 && j === n - 1)) {
        // neighbours share one corner, and may not lie on each other
        const [far1, mid, far2] = j === i + 1 ? [a, b, d] : [c, a, b];
        if (on(mid, far1, far2) || on(mid, far2, far1)) return true;
        continue;
      }
      if (side(a, b, c) * side(a, b, d) < 0 && side(c, d, a) * side(c, d, b) < 0) return true;
      if (on(a, b, c) || on(a, b, d) || on(c, d, a) || on(c, d, b)) return true;
    }
  return false;
}

/** A kick changes the next step: against the arrow on which the planet stands, or across it. */
export const kick = ({ x, v }, towards, across = 0) => ({ x, v: plus(plus(v, x, -towards), [-x[1], x[0]], across) });
export const go = ({ x, v }) => ({ x: plus(x, v), v });

/** Pairs of strings that cross: `s[i]` is the end of the string that begins at i. */
export function crossings(s) {
  const all = [];
  for (let i = 0; i < s.length; i++) for (let j = i + 1; j < s.length; j++) if (s[i] > s[j]) all.push([i, j]);
  return all;
}
export const orders = (n) => (n === 0 ? [[]] : orders(n - 1).flatMap((s) => Array.from({ length: n }, (_, k) => [...s.slice(0, k), n - 1, ...s.slice(k)])));
export const turned = (s) => s.map((_, i) => s.indexOf(i));
const sign = (s) => (crossings(s).length % 2 ? -1 : 1);
/** The determinant by its formula, and the permanent if `plain`. The table is a list of rows. */
export const det = (m, plain = false) => orders(m.length).reduce((sum, s) => sum + (plain ? 1 : sign(s)) * s.reduce((p, i, j) => p * m[i][j], 1), 0);
export const times = (a, b) => a.map((r) => b[0].map((_, j) => r.reduce((s, x, k) => s + x * b[k][j], 0)));
export const flip = (m) => m[0].map((_, j) => m.map((r) => r[j]));

const mod = (a, n) => ((a % n) + n) % n;
/** Are two dots of the same kind for the steps a and b? */
export function sameKind(p, q, a, b) {
  const d = plus(p, q, -1), A = det2(a, b);
  return A !== 0 && mod(det2(d, b), Math.abs(A)) === 0 && mod(det2(a, d), Math.abs(A)) === 0;
}
/** The dots in the tile at the origin, with the two sides that meet there. */
export function tile(a, b) {
  const A = det2(a, b), all = [];
  if (!A) return all;
  const xs = [0, a[0], b[0], a[0] + b[0]], ys = [0, a[1], b[1], a[1] + b[1]];
  for (let x = Math.min(...xs); x <= Math.max(...xs); x++)
    for (let y = Math.min(...ys); y <= Math.max(...ys); y++) {
      const s = det2([x, y], b) / A, t = det2(a, [x, y]) / A;
      if (s >= 0 && s < 1 && t >= 0 && t < 1) all.push([x, y]);
    }
  return all;
}

/** A way as a list of steps, "r" and "u", from a start. */
export const places = (from, steps) => {
  const all = [from];
  for (const s of steps) all.push(plus(all[all.length - 1], s === "r" ? [1, 0] : [0, 1]));
  return all;
};
export const ways = (r, u) => (r < 0 || u < 0 ? [] : r + u === 0 ? [""] : [...ways(r - 1, u).map((w) => `r${w}`), ...ways(r, u - 1).map((w) => `u${w}`)]);
/** The first common place of two ways, as a number of steps, or -1. Both are on the same diagonal after each step. */
export const meeting = (p, q) => places(p.from, p.steps).findIndex((a, k) => a.join() === places(q.from, q.steps)[k]?.join());
export function tails(p, q) {
  const k = meeting(p, q);
  if (k < 0) return [p, q];
  return [{ from: p.from, steps: p.steps.slice(0, k) + q.steps.slice(k) }, { from: q.from, steps: q.steps.slice(0, k) + p.steps.slice(k) }];
}
/** Turn a corner of a way over, at the place k, if there is one. */
export const turn = (steps, k) => (k > 0 && k < steps.length && steps[k - 1] !== steps[k] ? steps.slice(0, k - 1) + steps[k] + steps[k - 1] + steps.slice(k + 1) : steps);

/** All piles in a room of n by n by n: heights that never grow away from the corner. */
export function piles(n) {
  const all = [];
  const go = (h, k) => {
    if (k === n * n) return all.push(Array.from({ length: n }, (_, i) => h.slice(i * n, i * n + n)));
    const i = Math.floor(k / n), j = k % n, top = Math.min(i ? h[k - n] : n, j ? h[k - 1] : n);
    for (let v = 0; v <= top; v++) go([...h, v], k + 1);
  };
  go([], 0);
  return all;
}
/** The faces that one sees: tops, and upright ones that look along the first or the second direction. */
export function faces(h) {
  const n = h.length, all = [];
  for (let i = 0; i < n; i++) for (let j = 0; j < n; j++) all.push({ kind: "top", at: [i, j, h[i][j]] });
  for (let k = 0; k < n; k++)
    for (let j = 0; j < n; j++) {
      all.push({ kind: "first", at: [h.filter((r) => r[j] > k).length, j, k] });
      all.push({ kind: "second", at: [j, h[j].filter((v) => v > k).length, k] });
    }
  return all;
}
/** From the room to the paper: one unit to the side is √3/2 wide, and heights count upwards. */
export const paper = ([x, y, z]) => [y - x, z - (x + y) / 2];
/** The line at the height k over the upright faces, from the left to the right: its places on the upright edges. */
export function layer(h, k) {
  const list = faces(h).filter((f) => f.kind !== "top" && f.at[2] === k).map((f) => {
    const [x, y, z] = f.at;
    return f.kind === "first" ? [paper([x, y, z + 0.5]), paper([x, y + 1, z + 0.5])] : [paper([x + 1, y, z + 0.5]), paper([x, y, z + 0.5])];
  });
  list.sort((a, b) => a[0][0] - b[0][0]);
  return [list[0][0], ...list.map((e) => e[1])];
}
/** Press the pile (i, j): one box more, or none if it is full; the others follow so that it stays a pile. */
export function pressed(h, i, j) {
  const n = h.length, v = h[i][j] === n ? 0 : h[i][j] + 1;
  return h.map((r, a) => r.map((w, b) => (v && a <= i && b <= j ? Math.max(w, v) : !v && a >= i && b >= j ? 0 : w)));
}

/** A net: towns 0, 1, …, and roads as pairs. The table without the last town. */
export const table = (towns, roads) => Array.from({ length: towns - 1 }, (_, t) => roads.map(([a, b]) => (t === a ? 1 : t === b ? -1 : 0)));
export const shadow = (towns, roads, chosen) => det(table(towns, chosen.map((k) => roads[k])));
/** Is there a round trip among the roads? */
export function round(towns, list) {
  const part = Array.from({ length: towns }, (_, i) => i);
  for (const [a, b] of list) {
    if (part[a] === part[b]) return true;
    const old = part[a];
    part.forEach((p, i) => p === old && (part[i] = part[b]));
  }
  return false;
}
export const choices = (n, k, from = 0) => (k === 0 ? [[]] : Array.from({ length: Math.max(0, n - from) }, (_, i) => from + i).flatMap((i) => choices(n, k - 1, i + 1).map((c) => [i, ...c])));
export const house = { towns: 5, roads: [[0, 1], [1, 2], [2, 3], [3, 0], [3, 4], [4, 2]] };
