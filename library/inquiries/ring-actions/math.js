// The mathematics of "A ring at work", without any drawing.
const mod = (a, n) => ((a % n) + n) % n;

// ---- the tables ----
/** A collection to seat: a clock with n hours, or the square 3 by 3. Elements are numbers 0 … n - 1; the square writes a + 3b. */
export const PARTIES = [5, 9, 13];
export const add = (n, x, y) => (n === 9 ? mod((x % 3) + (y % 3), 3) + 3 * mod(Math.floor(x / 3) + Math.floor(y / 3), 3) : mod(x + y, n));
export const neg = (n, x) => (n === 9 ? mod(-(x % 3), 3) + 3 * mod(-Math.floor(x / 3), 3) : mod(-x, n));
/** Ours: tables x, -x against f(x), -f(x), as a list of seats: two partners, then their two opponents. */
export const turnOf = (n, x) => (n === 9 ? neg(9, Math.floor(x / 3)) % 3 + 3 * (x % 3) : mod((n === 5 ? 2 : 5) * x, n));
export function ours(n) {
  const seen = new Set([0]), out = [];
  for (let x = 1; x < n; x++) if (!seen.has(x)) { const t = [x, neg(n, x), turnOf(n, x), neg(n, turnOf(n, x))]; t.forEach((v) => seen.add(v)); out.push(...t); }
  return out;
}
/** How often each pair is together and against each other in all n rounds. */
export function tally(n, seats) {
  const w = {}, a = {}, put = (o, x, y) => { const k = x < y ? `${x},${y}` : `${y},${x}`; o[k] = (o[k] ?? 0) + 1; };
  for (let s = 0; s < n; s++) for (let i = 0; i + 3 < seats.length; i += 4) {
    const [p, q, r, t] = seats.slice(i, i + 4).map((x) => add(n, x, s));
    put(w, p, q), put(w, r, t);
    for (const x of [p, q]) for (const y of [r, t]) put(a, x, y);
  }
  let once = 0, twice = 0;
  for (let x = 0; x < n; x++) for (let y = x + 1; y < n; y++) { if (w[`${x},${y}`] === 1) once++; if (a[`${x},${y}`] === 2) twice++; }
  return { once, twice, pairs: (n * (n - 1)) / 2 };
}
export function seatsSay(n, seats, round) {
  const left = n - 1 - seats.length, k = seats.length % 4;
  if (left) return `${k === 0 ? "Tap somebody for the next table." : k === 1 ? "Now tap the partner." : k === 2 ? "Now somebody who plays against these two." : "And that person's partner."} Without a seat: $${left}$, besides the one who sits out.`;
  const t = tally(n, seats), fine = t.once === t.pairs && t.twice === t.pairs;
  return `Round $${round + 1}$ of $${n}$. In all rounds together, $${t.once}$ of the $${t.pairs}$ pairs are partners exactly once, and $${t.twice}$ are opponents exactly twice.${fine ? " Everybody is content." : ""}`;
}

// ---- turning a clock ----
export const roots = (n) => Array.from({ length: n }, (_, m) => m).filter((m) => mod(m * m + 1, n) === 0);
export const turnsSay = (n, m) => {
  const q = (m * m) % n;
  return `Times $${m}$, done twice, is times $${m * m}$${q === m * m ? "." : `, and on this clock that is times $${q}$.`} ${mod(m * m + 1, n) === 0 ? "This is the same as times $-1$: a quarter turn." : `Times $-1$ would be times $${n - 1}$.`}`;
};

// ---- grids ----
const c = { add: (a, b) => [a[0] + b[0], a[1] + b[1]], mul: (a, b) => [a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0]], sub: (a, b) => [a[0] - b[0], a[1] - b[1]] };
c.div = (a, b) => { const d = b[0] ** 2 + b[1] ** 2; return [(a[0] * b[0] + a[1] * b[1]) / d, (a[1] * b[0] - a[0] * b[1]) / d]; };
export const C = c;
/** name, tau, and the smallest a, b, c with a tau^2 + b tau + c = 0, if there are any. */
export const GRIDS = [
  ["Squares", [0, 1], [1, 0, 1]],
  ["Triangles", [0.5, Math.sqrt(3) / 2], [1, -1, 1]],
  ["$1$ by $\\sqrt2$", [0, Math.SQRT2], [1, 0, 2]],
  ["Slanted", [-0.25, Math.sqrt(15) / 4], [2, 1, 2]],
  ["$1$ by $\\sqrt[3]2$", [0, Math.cbrt(2)], null],
];
export const dot = (g, p, q) => c.add([p, 0], c.mul([q, 0], g[1]));
/** Where p + q tau sends tau, in the coordinates of the grid: [r, s] with z tau = r + s tau, whole or not. */
export function image(g, p, q) {
  const [x, y] = c.mul(dot(g, p, q), g[1]), s = y / g[1][1];
  return [x - s * g[1][0], s];
}
export const fits = (g, p, q) => q === 0 || Boolean(g[2] && q % g[2][0] === 0);
/** One dot in how many is hit. */
export const share = (g, p, q) => { const [r, s] = image(g, p, q); return Math.round(Math.abs(p * s - q * r)); };
export function gridSays(g, p, q) {
  if (!p && !q) return "Everything is crushed into one dot. Tap another dot.";
  if (!fits(g, p, q)) return "The first dot has gone to the dot you tapped, but others land beside the dots.";
  const n = share(g, p, q), how = q ? "The grid is turned" : p > 0 ? "The grid is stretched, without a turn" : "The grid is turned by a half";
  return `${how}, and every dot lands on a dot. ${n === 1 ? "Every dot is hit." : `One dot in $${n}$ is hit.`}`;
}

// ---- what two maps can do together: matrices [a, b, c, d] on pairs modulo 3 ----
export const BUTTONS = [["Quarter turn", [0, 2, 1, 0]], ["Mirror", [1, 0, 0, 2]], ["Shear", [1, 1, 0, 1]], ["Forget", [1, 0, 0, 0]], ["Turn and add", [1, 2, 1, 1]]];
export const mm = ([a, b, c2, d], [e, f, g, h], n = 3) => [a * e + b * g, a * f + b * h, c2 * e + d * g, c2 * f + d * h].map((v) => v % n);
/** All maps one gets from the given ones and the identity by adding and by doing one after the other. */
export function closure(gens, n = 3) {
  const key = String, have = new Map([[key([0, 0, 0, 0]), [0, 0, 0, 0]]]), basis = [];
  const take = (m) => { if (have.has(key(m))) return; basis.push(m); for (const x of [...have.values()]) for (let k = 1; k < n; k++) { const y = x.map((v, i) => (v + k * m[i]) % n); have.set(key(y), y); } };
  take([1, 0, 0, 1]);
  for (let i = 0; i < basis.length; i++) for (const g of gens) take(mm(g, basis[i], n));
  return [...have.values()];
}
/** The lines through 0 that all given maps keep, each by one vector. */
export const kept = (gens, n = 3) => [...Array.from({ length: n }, (_, k) => [1, k]), [0, 1]].filter(([x, y]) => gens.every(([a, b, c2, d]) => ((a * x + b * y) * y - (c2 * x + d * y) * x) % n === 0));
export function mapsSay(gens) {
  const k = closure(gens).length, l = kept(gens).length;
  return `One gets $${k}$ of the $81$ maps. ${l ? (l === 1 ? "One line through the middle is kept by both." : l === 4 ? "All four lines through the middle are kept." : "Two lines through the middle are kept by both.") : "No line through the middle is kept by both."}`;
}

// ---- tearing ----
export const tearSays = (a, b, d) => `Above there ${a === 1 ? "is $1$ sheet" : `are $${a}$ sheets`}, below $${b}$. ${a === b ? "Now each sheet above has one below." : (a - b) % (d - 1) === 0 ? "" : d === 3 ? "One number is odd, the other is even." : ""}`.trim();

// ---- knots ----
const twist = (n) => (s) => { const r = 2 + 0.75 * Math.cos(n * s); return [r * Math.cos(2 * s), r * Math.sin(2 * s), -Math.sin(n * s)]; };
const eight = (s) => { const r = 2 + Math.cos(2 * s); return [r * Math.cos(3 * s), r * Math.sin(3 * s), Math.sin(4 * s)]; };
export const KNOTS = [["$3$ crossings", twist(3)], ["$5$ crossings", twist(5)], ["$7$ crossings", twist(7)], ["Figure eight", eight]];
/** The crossings and arcs of a closed curve, found by looking: each arc runs from one lower passage to the next. */
export function trace(f, N = 720) {
  const p = Array.from({ length: N }, (_, i) => f((2 * Math.PI * (i + 0.37)) / N)), hits = [];
  for (let i = 0; i < N; i++) for (let j = i + 2; j < N; j++) {
    if (i === 0 && j === N - 1) continue;
    const a = p[i], b = p[(i + 1) % N], e = p[j], g = p[(j + 1) % N], u = [b[0] - a[0], b[1] - a[1]], v = [g[0] - e[0], g[1] - e[1]], w = u[0] * v[1] - u[1] * v[0];
    if (!w) continue;
    const s = ((e[0] - a[0]) * v[1] - (e[1] - a[1]) * v[0]) / w, t = ((e[0] - a[0]) * u[1] - (e[1] - a[1]) * u[0]) / w;
    if (s < 0 || s >= 1 || t < 0 || t >= 1) continue;
    const up = a[2] + s * (b[2] - a[2]) > e[2] + t * (g[2] - e[2]);
    // positive: upper strand going north, lower strand from east to west
    hits.push({ over: up ? i + s : j + t, under: up ? j + t : i + s, sign: Math.sign(up ? w : -w) });
  }
  hits.sort((x, y) => x.under - y.under);
  const k = hits.length, arc = (at) => { const i = hits.findIndex((h) => at < h.under); return i < 0 ? 0 : i; };
  // arc i ends at the lower passage i; arc 0 begins after the last one
  return { points: p, hits, k, crossings: hits.map((h, i) => ({ over: arc(h.over), from: i, to: (i + 1) % k, sign: h.sign })) };
}
/** New names for the arcs: 0 and 1 at a positive crossing, 2 the arc that goes on there. Returns [names, order of the crossings]. */
export function plan({ k, crossings }) {
  const first = crossings.find((x) => x.sign > 0), name = new Map([[first.from, 0], [first.over, 1], [first.to, 2]]), steps = [[first, "to"]], used = new Set([first]);
  for (let go = true; go; ) {
    go = false;
    for (const x of crossings) if (!used.has(x)) {
      const miss = ["over", "from", "to"].filter((w) => !name.has(x[w]));
      if (miss.length > 1 || miss[0] === "over") continue;
      used.add(x), go = true;
      if (miss.length) name.set(x[miss[0]], name.size), steps.push([x, miss[0]]);
      else steps.push([x, null]);
      break;
    }
  }
  if (name.size !== k) throw new Error("some arc was not reached");
  return { name, steps };
}
/** The places of the arcs for a factor t, if arc 0 is at 0 and arc 1 at 1, and by how much the last crossings fail. */
export function colours(pl, t) {
  const at = [[0, 0], [1, 0]], one = [1, 0], back = c.sub(one, t);
  let gap = 0;
  for (const [x, miss] of pl.steps) {
    const o = at[pl.name.get(x.over)], [y, z] = x.sign > 0 ? ["from", "to"] : ["to", "from"], Y = at[pl.name.get(x[y])], Z = at[pl.name.get(x[z])];
    if (miss === z) at[pl.name.get(x[z])] = c.add(c.mul(t, Y), c.mul(back, o));
    else if (miss === y) at[pl.name.get(x[y])] = c.div(c.sub(Z, c.mul(back, o)), t);
    else gap = Math.max(gap, Math.hypot(...c.sub(Z, c.add(c.mul(t, Y), c.mul(back, o)))));
  }
  return { at, gap };
}
/** The factors with which a knot closes. */
export const closing = (i) => i === 3 ? [[(3 + Math.sqrt(5)) / 2, 0], [(3 - Math.sqrt(5)) / 2, 0]] : Array.from({ length: 2 * i + 2 }, (_, k) => { const a = (2 * Math.PI * (k + 1)) / (2 * i + 3); return [-Math.cos(a), -Math.sin(a)]; });
export const knotSays = (gap) => (gap < 1e-9 ? "Every crossing is content. The knot is coloured." : `At the last crossing the colour that arrives and the colour that should be there are $${gap < 0.005 ? "0.01" : gap.toFixed(2)}$ apart.`);
