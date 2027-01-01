// The mathematics of the pieces: motions (w, t), rods (d, a x d), and what they say to each other.
export const range = (n) => [...Array(n).keys()];
export const dot = (a, b) => a.reduce((s, x, i) => s + x * b[i], 0);
export const add = (a, b, k = 1) => a.map((x, i) => x + k * b[i]);
export const times = (k, a) => a.map((x) => k * x);
export const cross = (a, b) => [a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0]];
export const size = (a) => Math.sqrt(dot(a, a));
/** The row of a rod through the point a in the direction d, to be multiplied with (w, t). */
export const row = (a, d) => [...cross(a, d), ...d];
export const velocity = (m, x) => add(m.slice(3), cross(m.slice(0, 3), x));

/** Elimination: the free solutions of the equations and the rank. */
export function solve(rows, n = 6) {
  const a = rows.map((r) => [...r]), lead = [];
  for (let c = 0; c < n && lead.length < a.length; c++) {
    const k = lead.length;
    let best = k;
    for (let i = k; i < a.length; i++) if (Math.abs(a[i][c]) > Math.abs(a[best][c])) best = i;
    if (Math.abs(a[best][c]) < 1e-9) continue;
    [a[k], a[best]] = [a[best], a[k]];
    a[k] = times(1 / a[k][c], a[k]);
    for (let i = 0; i < a.length; i++) if (i !== k) a[i] = add(a[i], a[k], -a[i][c]);
    lead.push(c);
  }
  const free = range(n).filter((c) => !lead.includes(c));
  return { rank: lead.length, left: free.map((f) => range(n).map((c) => (c === f ? 1 : lead.includes(c) ? -a[lead.indexOf(c)][f] + 0 : 0))) };
}
export function det(m) {
  const a = m.map((r) => [...r]);
  let d = 1;
  for (let c = 0; c < a.length; c++) {
    let p = c;
    for (let i = c; i < a.length; i++) if (Math.abs(a[i][c]) > Math.abs(a[p][c])) p = i;
    if (!a[p][c]) return 0;
    if (p !== c) [a[p], a[c], d] = [a[c], a[p], -d];
    d *= a[c][c];
    for (let i = c + 1; i < a.length; i++) a[i] = add(a[i], a[c], -a[i][c] / a[c][c]);
  }
  return d;
}
/** Which kind of motion (w, t) is. */
export function kind(m) {
  const w = m.slice(0, 3), t = m.slice(3);
  if (size(w) < 1e-9) return size(t) < 1e-9 ? "none" : "shift";
  return Math.abs(dot(w, t)) < 1e-9 ? "turn" : "screw";
}
export const pitch = (m) => dot(m.slice(0, 3), m.slice(3)) / dot(m.slice(0, 3), m.slice(0, 3));
export const axis = (m) => times(1 / dot(m.slice(0, 3), m.slice(0, 3)), cross(m.slice(0, 3), m.slice(3)));

// ---------------------------------------------------------------- the plate
/** Lines in the plane as (n, k): the points with n.x = k, with |n| = 1. */
export const lineOf = (p, q) => {
  const d = add(q, p, -1), l = Math.hypot(...d), n = [-d[1] / l, d[0] / l];
  return [...n, dot(n, p)];
};
export const crossing = ([a, b, e], [c, d, f]) => {
  const q = a * d - b * c;
  return Math.abs(q) < 1e-9 ? null : [(e * d - b * f) / q, (a * f - e * c) / q];
};
/** What three lines leave to a plate: a point to turn about, a direction to shift in, or nothing. */
export function plate(lines) {
  const [p, q, r] = lines, par = (l, m) => !crossing(l, m); // the same test as in snap
  if (par(p, q) && par(p, r)) return { shift: [p[0], p[1]] };
  const c = par(p, q) ? crossing(p, r) : crossing(p, q), last = par(p, q) ? q : r;
  // the common point may be very far away: then only the direction towards it can be exact
  return Math.abs(dot(last.slice(0, 2), c) - last[2]) < 1e-8 * (1 + Math.hypot(...c)) ? { centre: c } : {};
}
/** A pulled end is drawn to a place where the three lines meet or are parallel, if it is near. */
export function snap(pin, end, others, near = 7) {
  const c = crossing(...others), far = Math.hypot(...add(end, pin, -1));
  let dir;
  if (!c) dir = [-others[0][1], others[0][0]];
  else if (Math.hypot(...add(c, pin, -1)) < 1) return end;
  else dir = add(c, pin, -1);
  const l = Math.hypot(...dir), u = times((dot(dir, add(end, pin, -1)) < 0 ? -1 : 1) / l, dir), goal = add(pin, times(far, u));
  return Math.hypot(...add(goal, end, -1)) < near ? goal : end;
}
export const plateWords = (s, far) => (s.centre || s.shift ? `The plate is not held. The arrows show velocities that all three rods allow. ${s.shift ? "The three lines have the same direction." : far ? "The three lines meet outside the picture." : "Look at the three lines."}` : "The plate is held.");

// ---------------------------------------------------------------- the block
/** The twelve edges of the cube: direction k and the two other coordinates. */
export const edges = range(3).flatMap((k) => [[0, 0], [1, 0], [0, 1], [1, 1]].map(([u, v]) => {
  const a = [0, 0, 0], d = [0, 0, 0], o = range(3).filter((i) => i !== k);
  a[o[0]] = u;
  a[o[1]] = v;
  d[k] = 1;
  return { k, a, d, row: row(a, d) };
}));
export const corners = range(8).map((i) => [i & 1, (i >> 1) & 1, i >> 2]);
export function block(on) {
  const { rank, left } = solve(edges.filter((_, i) => on[i]).map((e) => e.row));
  let m = left[0];
  if (m) {
    const most = Math.max(...corners.map((c) => size(velocity(m, c))));
    m = times(1 / most, m);
  }
  return { rods: on.filter(Boolean).length, rank, motion: m };
}
export function blockWords({ rods, rank }) {
  const n = 6 - rank, r = `${rods} rod${rods === 1 ? "" : "s"}.`;
  if (!n) return `${r} The block is held.${rods > 6 ? " But you have used more than six." : ""}`;
  return `${r} ${n === 1 ? "One independent motion is" : `${n} independent motions are`} left.${rods > rank ? ` You can remove ${rods - rank === 1 ? "one suitable rod" : `${rods - rank} suitable rods together`} without changing the allowed motions, but no more.` : ""}`;
}

/** Where the block with the six rods of chapter 4 carries x if it goes on with its screw, turned by `deg`. */
export function along(x, deg) {
  const w = [Math.SQRT1_2, 0, Math.SQRT1_2], c = [0, 0.5, 0], a = (deg * Math.PI) / 180, p = add(x, c, -1), u = times(dot(w, p), w), v = add(p, u, -1);
  // a full motion with the length sqrt 2 of omega slides by h omega, so by -1/2 for each unit of the angle
  return add(add(add(c, u), add(times(Math.cos(a), v), cross(w, v), Math.sin(a))), w, -a / 2);
}
export const screwWords = (deg) => (deg ? `Turned by $${deg}$ degrees about the axis, and at the same time moved along it by about $${(Math.abs(deg) * Math.PI / 360).toFixed(2)}$ edges.` : "The block at the beginning, with its axis and its six rods.");

// ---------------------------------------------------------------- the still point
/** Sideways velocity of x if everything turns about c with speed 1. */
export const about = (c, x) => [-(x[1] - c[1]), x[0] - c[0]];
export const still = (any) => {
  let c;
  do c = [any(7) - 3, any(7) - 3];
  while (!c[0] && !c[1]);
  return c;
};
/** `x` is the point pressed last, `k` the number of presses. */
export const stillWords = (c, x, k) => {
  if (!k) return "Nothing pressed yet. Look for the point where no arrow appears.";
  const v = about(c, x), n = `${k} press${k === 1 ? "" : "es"}`;
  return !v[0] && !v[1] ? `Found with ${n}. Here the block does not move sideways.` : `After ${n}: the point $(${x.join(", ")})$, pressed last, moves with the sideways velocity $(${v.join(", ")})$.`;
};

// ---------------------------------------------------------------- four rods
export const fourRods = (c) => [
  [[0, 0, 0], [1, 0, 0]],
  [[0, 0, 1], [0, 1, 0]],
  [[1, 1, 0], [0, 0, 1]],
  [[c / 2, c / 2, 0.5], [1, -1, 0]],
];
/** The lines from (a, 0, 0) to (0, b, 1) that meet or are parallel to each of the four rods. */
export function common(c) {
  const q = c * c - 2 * c;
  if (q < 0) return [];
  const s = Math.sqrt(q);
  return s ? [[c + s, c - s], [c - s, c + s]] : [[c, c]];
}
const f2 = (x) => String(Math.round(x * 100) / 100);
export const fourWords = (c) => {
  const l = common(c), exact = l.flat().every((x) => Math.abs(100 * x - Math.round(100 * x)) < 1e-9), say = ([a, b]) => `from $(${f2(a)}, 0, 0)$ to $(0, ${f2(b)}, 1)$`;
  return l.length === 2 ? `Two lines meet all four rods: ${say(l[0])}, and ${say(l[1])}.${exact ? "" : " The numbers are rounded to hundredths."}` : l.length ? `One line meets all four rods${c ? "" : ", if one lets it be parallel to the third"}: ${say(l[0])}.` : "No line meets all four rods. The block still has motions, but no turn.";
};

// ---------------------------------------------------------------- the wasted rod
export const uselessWords = (r, m) => {
  const v = r + m;
  return v ? `Point: $${r}$ sideways, $1$ up. Rod: $1$ sideways, $${m}$ up. The product is $${r}\\cdot 1+1\\cdot ${m < 0 ? `(${m})` : m}=${v}$. The rod stops the screw.` : `Point: $${r}$ sideways, $1$ up. Rod: $1$ sideways, $${m}$ up. The product is $0$. This rod is wasted.`;
};

// ---------------------------------------------------------------- the platform
const rad = Math.PI / 180;
/** Base A and platform B, equilateral, with radii 1 and r, height h; 0 degrees is the usual position. */
export function platform(deg, r = 0.7, h = 1) {
  const at = (q, i, w, z) => [q * Math.cos((120 * i + w) * rad), q * Math.sin((120 * i + w) * rad), z];
  return { A: range(3).map((i) => at(1, i, 90, 0)), B: range(3).map((i) => at(r, i, 270 + deg, h)) };
}
const legs = [[0, 1], [0, 2], [1, 2], [1, 0], [2, 0], [2, 1]];
export const rodsOf = ({ A, B }) => legs.map(([b, a]) => [A[a], B[b]]);
export const loose = (p) => det(rodsOf(p).map(([a, b]) => row(b, add(a, b, -1))));
/** E_i(B_j), with E_i the plane through B_i and the two corners of the base that belong to it. */
export function table({ A, B }) {
  return range(3).map((i) => {
    const [j, k] = range(3).filter((x) => x !== i), n = cross(add(A[j], B[i], -1), add(A[k], B[i], -1));
    return range(3).map((q) => (q === i ? 0 : dot(n, add(B[q], B[i], -1))));
  });
}
export const criterion = (e) => e[0][1] * e[1][2] * e[2][0] + e[0][2] * e[2][1] * e[1][0];
export const platformWords = (deg) => (deg === 90 || deg === 270 ? "The platform is loose. The three lines have a common point." : `Turned by ${deg} degrees. The rods hold the platform.`);

// ---------------------------------------------------------------- rods with a little play
/** The angle by which a plate can turn about its middle if each rod may become longer by e (in centimetres). */
export const playMiddle = (e, r = 10, s = 20) => Math.acos((r * r + s * s - (s - r + e) ** 2) / (2 * r * s));
/** The same for rods of length l along the rim of a plate of radius r. */
export function playRim(e, r = 10, l = 10) {
  // outer end at (r, l), pin at r(cos x, sin x); the length grows if the plate turns by x < 0
  const len = (x) => Math.hypot(r - r * Math.cos(x), l - r * Math.sin(x));
  let lo = 0, hi = 1;
  for (let i = 0; i < 60; i++) {
    const m = (lo + hi) / 2;
    if (len(-m) > l + e) hi = m;
    else lo = m;
  }
  return lo;
}
const deg2 = (x) => (Math.round((x / rad) * 100) / 100).toFixed(2);
export const playWords = (tenths) => (tenths ? `A play of $${(tenths / 10).toFixed(2)}$ millimetres. The left plate can turn by about $${deg2(playMiddle(tenths / 100))}$ degrees, and the right one by about $${deg2(playRim(tenths / 100))}$ degrees.` : "No play. Neither plate can move.");
