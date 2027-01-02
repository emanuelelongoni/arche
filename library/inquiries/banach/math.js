// The mathematics of the pieces, without a page.
export const show = (x, d = 2) => x.toFixed(d).replace("-", "−");

// clones: a set of fields [i, j], as text "i,j"
export const SIZE = 8;
export const MARKED = ["0,0", "1,0", "0,1"];
export const begin = (three) => new Set(three ? MARKED : ["0,0"]);
/** What happens if the clone on "i,j" splits: a new set, or a sentence that says why it cannot. */
export function split(set, at) {
  const [i, j] = at.split(",").map(Number), up = `${i},${j + 1}`, right = `${i + 1},${j}`;
  if (!set.has(at)) return "There is no clone on this field.";
  if (set.has(up) && set.has(right)) return "This clone cannot split. The fields above and to the right of it are both taken.";
  if (set.has(up)) return "This clone cannot split. The field above it is taken.";
  if (set.has(right)) return "This clone cannot split. The field to the right of it is taken.";
  if (i + 1 >= SIZE || j + 1 >= SIZE) return "The board goes on for ever, but the picture ends here. Try another clone, take a move back, or begin again.";
  const next = new Set(set);
  next.delete(at), next.add(up), next.add(right);
  return next;
}
export function cloneWords(set, moves) {
  const left = MARKED.filter((f) => set.has(f)).length, c = set.size === 1 ? "one clone" : `${set.size} clones`;
  if (!moves) return `There ${set.size === 1 ? "is" : "are"} ${c} on the board. Press one.`;
  return `After ${moves === 1 ? "one move" : `${moves} moves`} there are ${c}. ${left ? `${["", "One marked field is", "Two marked fields are", "All three marked fields are"][left]} still taken.` : "All three marked fields are free!"}`;
}

// mix: four bottles, sugar and acid in grams per litre
export const BOTTLES = [["water", 0, 0], ["pear", 10, 2], ["currant", 9, 9], ["lemon", 2, 8]];
/** The walls: what is measured, and the largest value for a bottle. */
export const WALLS = [
  { w: [1, -5], c: 0, name: "the sugar minus five times the acid" },
  { w: [7, 1], c: 72, name: "seven times the sugar plus the acid" },
  { w: [-1, 7], c: 54, name: "seven times the acid minus the sugar" },
  { w: [-4, 1], c: 0, name: "the acid minus four times the sugar" },
];
export const measure = ([a, b], [x, y]) => a * x + b * y;
/** Shares of as few bottles as possible that give the point, or null. */
export function shares(p) {
  const B = BOTTLES.map((b) => [b[1], b[2]]), out = (list) => (list.every(([, s]) => s > -1e-9) ? list.filter(([, s]) => s > 1e-9) : null);
  for (let i = 0; i < 4; i++) if (Math.hypot(B[i][0] - p[0], B[i][1] - p[1]) < 1e-9) return [[i, 1]];
  for (let i = 0; i < 4; i++) for (let j = i + 1; j < 4; j++) {
    const d = [B[j][0] - B[i][0], B[j][1] - B[i][1]], e = [p[0] - B[i][0], p[1] - B[i][1]], s = (d[0] * e[0] + d[1] * e[1]) / (d[0] ** 2 + d[1] ** 2);
    if (Math.abs(d[0] * e[1] - d[1] * e[0]) < 1e-9) { const r = out([[i, 1 - s], [j, s]]); if (r) return r; }
  }
  for (let i = 0; i < 4; i++) for (let j = i + 1; j < 4; j++) for (let k = j + 1; k < 4; k++) {
    const a = [B[j][0] - B[i][0], B[j][1] - B[i][1]], b = [B[k][0] - B[i][0], B[k][1] - B[i][1]], e = [p[0] - B[i][0], p[1] - B[i][1]], D = a[0] * b[1] - a[1] * b[0];
    const s = (e[0] * b[1] - e[1] * b[0]) / D, t = (a[0] * e[1] - a[1] * e[0]) / D, r = out([[i, 1 - s - t], [j, s], [k, t]]);
    if (r) return r;
  }
  return null;
}
/** The wall that the point crosses farthest, or null. */
export function wall(p) {
  const over = WALLS.map((v) => (measure(v.w, p) - v.c) / Math.hypot(...v.w)), k = over.indexOf(Math.max(...over));
  return over[k] > 1e-9 ? WALLS[k] : null;
}
const plain = (x) => `$${show(x, Number.isInteger(x) ? 0 : 1)}$`;
export function mixWords(p) {
  const s = shares(p), order = `The order: ${plain(p[0])} grams of sugar and ${plain(p[1])} of acid. `;
  if (s) return s.length === 1 ? `${order}This is pure ${BOTTLES[s[0][0]][0]}.` : `${order}It can be mixed, with about ${s.map(([i, v]) => `$${show(100 * v, 0)}$ per cent ${BOTTLES[i][0]}`).join(s.length === 2 ? " and " : ", ")}.`;
  const v = wall(p);
  return `${order}It cannot be mixed. Measure *${v.name}*: no bottle shows more than $${v.c}$, and the order shows ${plain(measure(v.w, p))}.`;
}

// fingers: what the first player wins
export const WIN = [[-2, 3], [3, -4]];
/** The answer (0 for one finger, 1 for two) of somebody who expects one finger with the chance p. */
export const answer = (p) => (3 - 5 * p <= 7 * p - 4 + 1e-12 ? 0 : 1);
export const average = (p) => Math.min(3 - 5 * p, 7 * p - 4);
/** What the other expects from the moves so far: how often "one" came after the last move. */
export function habit(moves) {
  if (!moves.length) return 0.5;
  const last = moves.at(-1);
  let one = 0, all = 0;
  for (let i = 0; i + 1 < moves.length; i++) if (moves[i] === last) all++, (one += moves[i + 1] === 0);
  return all ? one / all : last === 0 ? 1 : 0;
}
export function fingerWords(rounds, sum, last) {
  if (!rounds) return "Nobody has shown anything yet.";
  const n = (k) => (k ? "two" : "one"), s = `Last round: you showed ${n(last[0])}, the other ${n(last[1])}. `, a = sum / rounds;
  return `${s}After ${rounds === 1 ? "one round" : `$${rounds}$ rounds`} you have ${sum === 0 ? "won and lost equally much" : `${sum > 0 ? "won" : "lost"} $${Math.abs(sum)}$ ${Math.abs(sum) === 1 ? "coin" : "coins"}`}, on average $${show(a, 3)}$ per round.`;
}

// towns
const sub = (a, b) => [a[0] - b[0], a[1] - b[1]], dot = (a, b) => a[0] * b[0] + a[1] * b[1], len = (a) => Math.hypot(...a), unit = (a) => { const l = len(a); return l < 1e-12 ? [0, 0] : [a[0] / l, a[1] / l]; };
export const total = (P, A) => A.reduce((s, a) => s + len(sub(a, P)), 0);
/** Two places count as the same below this distance. */
const same = (a, b) => len(sub(a, b)) < 1e-9, towards = (a, P) => (same(a, P) ? [0, 0] : unit(sub(a, P)));
/** The best place for the well, and arrows with the sum 0 and no length above 1. At the best place they show the whole length. */
export function best(A) {
  for (let k = 0; k < A.length; k++) {
    const e = A.map((a) => towards(a, A[k])), s = e.reduce((x, y) => [x[0] + y[0], x[1] + y[1]], [0, 0]), m = A.filter((a) => same(a, A[k])).length;
    if (len(s) <= m + 1e-9) return { at: A[k], arrows: balanced(A.map((a, i) => (same(a, A[k]) ? [-s[0] / m, -s[1] / m] : e[i]))) };
  }
  let P = [0, 1].map((i) => A.reduce((s, a) => s + a[i], 0) / A.length);
  for (let n = 0; n < 4000; n++) {
    const w = A.map((a) => 1 / Math.max(1e-12, len(sub(a, P)))), W = w.reduce((x, y) => x + y, 0);
    P = [0, 1].map((i) => A.reduce((s, a, k) => s + w[k] * a[i], 0) / W);
  }
  // then Newton's method, until the arrows cancel
  const pull = (Q) => A.reduce((s, a) => { const u = towards(a, Q); return [s[0] + u[0], s[1] + u[1]]; }, [0, 0]);
  for (let n = 0, g = pull(P); n < 60 && len(g) > 1e-13; n++) {
    let xx = 0, xy = 0, yy = 0;
    for (const a of A) { const d = sub(a, P), l = len(d), [x, y] = unit(d); (xx += (y * y) / l), (xy -= (x * y) / l), (yy += (x * x) / l); }
    const D = xx * yy - xy * xy, step = [(yy * g[0] - xy * g[1]) / D, (xx * g[1] - xy * g[0]) / D];
    let t = 1, Q, h;
    do { (Q = [P[0] + t * step[0], P[1] + t * step[1]]), (h = pull(Q)), (t /= 2); } while (!(len(h) < len(g)) && t > 1e-9);
    if (!(len(h) < len(g))) break;
    (P = Q), (g = h);
  }
  return { at: P, arrows: balanced(A.map((a) => towards(a, P))) };
}
/** The arrows with the sum 0 and no length above 1, so that they never show more than the pipes. */
function balanced(e) {
  const s = e.reduce((x, y) => [x[0] + y[0], x[1] + y[1]], [0, 0]), f = e.map((v) => [v[0] - s[0] / e.length, v[1] - s[1] / e.length]), m = Math.max(1, ...f.map(len));
  return f.map((v) => [v[0] / m, v[1] / m]);
}
export const along = (P, A, arrows) => A.reduce((s, a, i) => s + dot(arrows[i], sub(a, P)), 0);
/** The same for every well, since the arrows have the sum 0. Here it is worked out without the well. */
export const shadow = (A, arrows) => A.reduce((s, a, i) => s + dot(arrows[i], sub(a, A[0])), 0);
/** Two decimals, a half rounded up, also if the computer misses the half by a hair. */
const hundredths = (x) => show(Math.floor(x * 100 + 0.5 + 1e-7) / 100);
/** P and A in the units of the picture, `km` of them to a kilometre. At the best place both lengths are equal, and they are shown so. */
export const townWords = (P, A, arrows, km = 1) => {
  const w = arrows ? shadow(A, arrows) : 0, all = Math.max(w, total(P, A)), same = arrows && all - w < 1e-7 * km;
  const s = `The three pipes together are about $${hundredths((same ? w : all) / km)}$ kilometres long.`;
  return arrows ? `${s} Measured along the arrows it is about $${hundredths(w / km)}$ kilometres.` : s;
};

// rain: a net from the side, a line through points; the frame goes from the first to the last
export const netLength = (pts) => pts.slice(1).reduce((s, p, i) => s + len(sub(p, pts[i])), 0);
/** How often the net passes the vertical line at x to the right, less how often to the left. */
export const passes = (pts, x) => pts.slice(1).reduce((s, p, i) => s + (pts[i][0] < x && p[0] >= x ? 1 : pts[i][0] >= x && p[0] < x ? -1 : 0), 0);
export function rainWords(pts, threads) {
  const r = netLength(pts) / (pts.at(-1)[0] - pts[0][0]), n = threads.reduce((s, x) => s + passes(pts, x), 0);
  return `The net is $${show(r)}$ times as long as the frame is wide. Passages of the threads of rain through it: $${n}$. Where the net is folded back, a thread can pass it more than once, and a passage from the wrong side counts as minus one.`;
}

// road: three games, both plans on n places
export const GAMES = {
  larger: { name: "a coin, for the larger number", f: (x, y) => Math.sign(x - y) },
  distance: { name: "the distance", f: (x, y) => Math.abs(x - y) },
  root: { name: "the root of the distance", f: (x, y) => Math.sqrt(Math.abs(x - y)) },
};
export const places = (kind, n) => Array.from({ length: n }, (_, i) => (kind === "larger" ? i + 1 : i / (n - 1)));
function solve(K) {
  const n = K.length, M = K.map((r) => [...r, 1]);
  for (let i = 0; i < n; i++) {
    let p = i;
    for (let r = i; r < n; r++) if (Math.abs(M[r][i]) > Math.abs(M[p][i])) p = r;
    [M[i], M[p]] = [M[p], M[i]];
    for (let r = 0; r < n; r++) if (r !== i) { const q = M[r][i] / M[i][i]; for (let c = i; c <= n; c++) M[r][c] -= q * M[i][c]; }
  }
  return M.map((r, i) => r[n] / r[i]);
}
/** The value for the one who wins f, and a best plan for each side. For the distances n is odd. */
export function plans(kind, n) {
  const at = places(kind, n), one = (k) => at.map((_, i) => +(i === k));
  if (kind === "larger") return { at, first: one(n - 1), second: one(n - 1), value: 0 };
  if (kind === "distance") return { at, first: at.map((_, i) => (i === 0 || i === n - 1 ? 0.5 : 0)), second: one((n - 1) / 2), value: 0.5 };
  const p = solve(at.map((x) => at.map((y) => GAMES.root.f(x, y)))), s = p.reduce((a, b) => a + b, 0), q = p.map((v) => v / s);
  return { at, first: q, second: q, value: 1 / s };
}
export function roadWords(kind, n) {
  const { first, value } = plans(kind, n);
  if (kind === "larger") return `Numbers from $1$ to $${n}$ are allowed. Both write $${n}$, the last one, and the value is $0$. If more numbers are allowed, both needles move on to the right.`;
  if (kind === "distance") return `$${n}$ places are allowed. The treasure is at one of the two ends, each with the chance $\\frac12$. The other side digs in the middle. The value is $0.5$.`;
  return `$${n}$ places are allowed. Both sides use all places, and both have the same plan: about $${show(100 * first[0], 1)}$ per cent at each end, and about $${show(100 * first[(n - 1) / 2], 1)}$ per cent in the middle. The value is about $${show(value, 3)}$.`;
}

// tree: words in a, A = a⁻¹, b, B = b⁻¹
export const INV = { a: "A", A: "a", b: "B", B: "b" };
const STEP = { a: [1, 0], A: [-1, 0], b: [0, 1], B: [0, -1] };
export const times = (s, w) => (w[0] === INV[s] ? w.slice(1) : s + w);
export function words(depth) {
  const out = [""];
  for (let i = 0; i < out.length; i++) if (out[i].length < depth) for (const s of "aAbB") if (out[i].at(-1) !== INV[s]) out.push(out[i] + s);
  return out;
}
/** Where a word is drawn: each step is half as long as the one before. */
export const spot = (w) => [...w].reduce(([x, y, l], s) => [x + l * STEP[s][0], y + l * STEP[s][1], l / 2], [0, 0, 1]).slice(0, 2);
export const branch = (s, depth) => words(depth).filter((w) => w[0] === s);
/** The branch of s, moved by s⁻¹ from the left, as far as it is drawn. */
export const moved = (s, depth) => branch(s, depth + 1).map((w) => times(INV[s], w));
const SIDE = { a: "right", A: "left", b: "upper", B: "lower" }, SIGN = { a: "a", A: "a^{-1}", b: "b", B: "b^{-1}" };
export const treeWords = (s, away) => away
  ? `Each word of the ${SIDE[s]} branch has lost its first letter $${SIGN[s]}$. Which part of the net is still empty?`
  : `The ${SIDE[s]} branch: all words that begin with $${SIGN[s]}$. To move it, multiply from the left with $${SIGN[INV[s]]}$.`;
