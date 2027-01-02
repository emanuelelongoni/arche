// What the pieces of "When must I leave?" calculate and say.
const R = (n) => Array.from({ length: n }, (_, i) => i);

// buses: [departure, arrival] in minutes after seven
export const BUSES = [[10, 70], [25, 50], [40, 95], [55, 80], [85, 110]];
export const clock = (m) => `${7 + Math.floor(m / 60)}:${String(m % 60).padStart(2, "0")}`;
/** The earliest arrival for somebody at the stop at the time t. */
export const arrive = (buses, t) => Math.min(Infinity, ...buses.filter(([a]) => a >= t).map(([, b]) => b));
/** The latest time at the stop for somebody who must arrive by s. */
export const leave = (buses, s) => Math.max(-Infinity, ...buses.filter(([, b]) => b <= s).map(([a]) => a));
export function busesSay(buses, t, s) {
  const f = arrive(buses, t), g = leave(buses, s);
  return `Whoever is at the stop at ${clock(t)} ${f === Infinity ? "gets no bus any more" : `is in the town at ${clock(f)} at the earliest`}. ` +
    `Whoever must be in the town at ${clock(s)} ${g === -Infinity ? "finds no bus that is early enough" : `has to be at the stop at ${clock(g)} at the latest`}.`;
}

// path
/** Press field (n, m): the column n gets the top edge m, or m - 1 if it reached m. The others follow. */
export function raise(f, n, m) {
  const h = f[n] >= m ? m - 1 : m;
  return f.map((v, i) => (i < n ? Math.min(v, h) : i > n ? Math.max(v, h) : h));
}
/** The steps of the path along the columns: "up" or "right". */
export function steps(f) {
  const out = [];
  let h = 0;
  for (const v of f) { while (h < v) { out.push("up"); h++; } out.push("right"); }
  return out;
}
const numbers = (list, kind) => list.map((k, i) => (k === kind ? i + 1 : 0)).filter(Boolean);
export const split = (f) => [numbers(steps(f), "right"), numbers(steps(f), "up")];
export function pathSays(f) {
  const [r, u] = split(f);
  return `Steps to the right: ${r.join(", ")}. Steps up: ${u.length ? u.join(", ") : "none yet"}.`;
}

// discs
const dist = (p, q) => Math.hypot(p[0] - q[0], p[1] - q[1]);
/** Centre and radius of the smallest circle round three points. */
export function around(P) {
  let best = null;
  const good = (c, r) => P.every((p) => dist(p, c) <= r + 1e-9) && (!best || r < best.r) && (best = { c, r });
  for (let i = 0; i < 3; i++) for (let j = 0; j < i; j++) good([(P[i][0] + P[j][0]) / 2, (P[i][1] + P[j][1]) / 2], dist(P[i], P[j]) / 2);
  const [[a, b], [c, d], [e, f]] = P, D = 2 * (a * (d - f) + c * (f - b) + e * (b - d));
  if (Math.abs(D) > 1e-9) {
    const q = [a * a + b * b, c * c + d * d, e * e + f * f], m = [(q[0] * (d - f) + q[1] * (f - b) + q[2] * (b - d)) / D, (q[0] * (e - c) + q[1] * (a - e) + q[2] * (c - a)) / D];
    good(m, dist(m, P[0]));
  }
  return best;
}
/** The points at most 1 away from all of Q, as a polygon round c, which has to be one of them. */
export function fits(Q, c, n = 240) {
  return R(n).map((k) => {
    const u = [Math.cos((2 * Math.PI * k) / n), Math.sin((2 * Math.PI * k) / n)];
    const r = Math.min(...Q.map((q) => { const w = [q[0] - c[0], q[1] - c[1]], b = w[0] * u[0] + w[1] * u[1]; return b + Math.sqrt(Math.max(0, b * b + 1 - w[0] ** 2 - w[1] ** 2)); }));
    return [c[0] + r * u[0], c[1] + r * u[1]];
  });
}
/** The places for wells, and the places for houses that fit them all. */
export function askTwice(P) {
  const { c, r } = around(P);
  if (r > 1 - 1e-6) return null;
  const wells = fits(P, c);
  return { wells, houses: fits(wells, c) };
}
export const longest = (P) => Math.max(dist(P[0], P[1]), dist(P[0], P[2]), dist(P[1], P[2]));
export const EVEN = [[0, -1 / Math.sqrt(3)], [-0.5, 1 / Math.sqrt(12)], [0.5, 1 / Math.sqrt(12)]];
export const discsSay = (P) => `The greatest distance between two houses is ${longest(P).toFixed(2)} km. ${askTwice(P) ? "There is room for wells that serve all three." : "No well, or just a single one, can serve all three."}`;

// prices
export const COSTS = [1, 2, 6, 4, 6, 9, 12];
export const earn = (f, p) => Math.max(...f.map((c, x) => p * x - c));
export const made = (f, p) => R(f.length).filter((x) => p * x - f[x] === earn(f, p));
export const PRICES = R(25).map((k) => -1 + k / 4);
/** What the market knows of f: the highest line below, at each place. All slopes between two points occur among the candidates. */
export function seen(f) {
  const ps = [-99, 99];
  f.forEach((a, x) => f.forEach((b, y) => y < x && ps.push((a - b) / (x - y))));
  return f.map((_, x) => Math.max(...ps.map((p) => p * x - earn(f, p))));
}
const or = (l) => (l.length === 1 ? `${l[0]}` : `${l.slice(0, -1).join(", ")} or ${l[l.length - 1]}`);
export function pricesSay(f, p) {
  const w = made(f, p), e = earn(f, p);
  return `At the price ${String(p).replace("-", "−")} the joiner makes ${or(w)} ${w.length === 1 && w[0] === 1 ? "table" : "tables"} and ${e < 0 ? `loses only ${-e}` : `earns ${e}`}.`;
}

// keys
export const KEYS = [(x) => 3 * x, (x) => 4 * x + 1];
export function reach(m, keys = KEYS, s = 1) {
  const S = new Set([s % m]);
  for (const x of S) for (const k of keys) S.add(k(x) % m);
  return S;
}
export function keysSay(m) {
  const S = reach(m), r = 2027 % m;
  return `On division by ${m} the calculator can show ${S.size === m ? `all ${m}` : `${S.size} of the ${m}`} remainders. 2027 leaves ${r}, and this one is ${S.has(r) ? "among them" : "not among them"}.`;
}

// gates: number of inputs and the operation
export const GATES = [
  ["and", 2, (x, y) => x & y], ["or", 2, (x, y) => x | y], ["not", 1, (x) => 1 - x], ["either or", 2, (x, y) => x ^ y],
  ["if x, then y", 2, (x, y) => (1 - x) | y], ["at least two of three", 3, (x, y, z) => +(x + y + z > 1)], ["one or three of three", 3, (x, y, z) => x ^ y ^ z], ["always 1", 1, () => 1],
].map(([name, n, f]) => ({ name, n, f }));
export const inputs = (n) => R(2 ** n).map((v) => R(n).map((i) => (v >> i) & 1));
export const table = (g) => inputs(g.n).map((v) => g.f(...v));
const flip = (v) => v.map((x) => 1 - x), below = (a, b) => a.every((x, i) => x <= b[i]);
export const REASONS = [
  ["keeps 0", "keep 0", (g) => g.f(...R(g.n).map(() => 0)) === 0],
  ["keeps 1", "keep 1", (g) => g.f(...R(g.n).map(() => 1)) === 1],
  ["keeps the order", "keep the order", (g) => inputs(g.n).every((a) => inputs(g.n).every((b) => !below(a, b) || g.f(...a) <= g.f(...b)))],
  ["even-handed", "are even-handed", (g) => inputs(g.n).every((a) => g.f(...flip(a)) === 1 - g.f(...a))],
  ["a sum", "are sums", (g) => { const e = R(g.n).map(() => 0), c = g.f(...e), on = R(g.n).map((i) => g.f(...e.map((_, j) => +(i === j))) ^ c); return inputs(g.n).every((a) => g.f(...a) === (c ^ a.reduce((t, x, i) => t ^ (x & on[i]), 0))); }],
];
export const has = (g) => REASONS.map(([, , t]) => t(g));
export function gatesSay(box) {
  if (!box.length) return "The box is empty.";
  const all = REASONS.filter(([, , t]) => box.every(t)).map(([, many]) => many);
  return all.length ? `All parts in the box ${all.length > 1 ? `${all.slice(0, -1).join(", ")} and ${all[all.length - 1]}` : all[0]}.` : "No property in the list belongs to all parts in the box.";
}
