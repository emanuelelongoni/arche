// The mathematics of the pieces. Complex numbers are pairs.
export const add = ([a, b], [c, d]) => [a + c, b + d];
export const sub = ([a, b], [c, d]) => [a - c, b - d];
export const mul = ([a, b], [c, d]) => [a * c - b * d, a * d + b * c];
export const by = (k, [a, b]) => [k * a, k * b];
export const len = ([a, b]) => Math.hypot(a, b);
export const dir = (t) => [Math.cos(t), Math.sin(t)];
export const dot = ([a, b], [c, d]) => a * c + b * d;
export const area = ([a, b], [c, d]) => a * d - b * c;
export const range = (n) => Array.from({ length: n }, (_, i) => i);
const TAU = 2 * Math.PI;
export const say = (x, d = 1) => {
  const s = d ? x.toFixed(d).replace(/\.?0+$/, "") : x.toFixed(d);
  return (s === "-0" ? "0" : s).replace("-", "−");
};
const NIL = 1e-12;
/** A number in words: d decimals, or more if it is small, so that two digits say something. Only what is 0 up to errors of the calculation is called 0. */
const digits = (x, d) => (Math.abs(x) < 10 ** (1 - d) ? Math.ceil(-Math.log10(Math.abs(x))) + 1 : d);
const rounded = (x, d) => Math.abs(x) >= NIL && Math.abs(Number(x.toFixed(digits(x, d))) - x) > 1e-9 * Math.abs(x);
const shown = (x, d) => (Math.abs(x) < NIL ? "0" : say(x, digits(x, d)));
export const val = (x, d = 1) => `${rounded(x, d) ? "about " : ""}$${shown(x, d)}$`;
/** The same after a letter in a formula: "= 2" or "≈ 1.73". */
export const eq = (x, d = 1) => `${rounded(x, d) ? "\\approx" : "="} ${shown(x, d)}`;

/* The ladder: its length, and a dot at the distance q from the foot along the line of the ladder. */
export const LADDER = 5;
export const ladder = (phi, q) => {
  const [c, s] = dir(phi);
  return { foot: [LADDER * c, 0], top: [0, LADDER * s], mark: [(LADDER - q) * c, q * s] };
};
export const ladderWords = (q, [x, y]) => {
  const rest = LADDER - q;
  return `The dot is $${say(Math.abs(q))}$ from the foot and $${say(Math.abs(rest))}$ from the top${q < 0 ? ", beyond the foot" : rest < 0 ? ", beyond the top" : ""}. Now it is ${val(Math.abs(x))} ${x < -NIL ? "behind the wall" : "from the wall"} and ${val(Math.abs(y))} ${y < -NIL ? "below" : "above"} the floor.`;
};

/* A board on a ladder with the length 2α. */
export const ALPHA = 2;
export const board = (phi, w) => add(by(ALPHA, dir(phi)), mul(w, dir(-phi)));
export const onBoard = (phi, p) => mul(sub(p, by(ALPHA, dir(phi))), dir(phi));
/** Half the length and half the width of the board. The pen stays on it. */
export const BOARD = [3, 2.4];
export const clampBoard = (w) => w.map((x, i) => Math.max(-BOARD[i], Math.min(BOARD[i], x)));
export const boardAxes = (w) => [ALPHA + len(w), Math.abs(ALPHA - len(w))];
export const boardWords = (w) => {
  const [a, b] = boardAxes(w), r = len(w);
  const what = r < 0.06 ? "It draws a circle" : b < 0.06 ? "It runs to and fro on a segment" : `Its curve is ${val(2 * a)} long and ${val(2 * b)} wide`;
  return `The pen is ${val(r)} from the middle of the ladder. ${what}.`;
};

/* A ball on a spring with z'' = −k z, for k = 1, 0, −1. */
export const run = (k, A, B, t) => (k > 0 ? [Math.cos(t), Math.sin(t)] : k < 0 ? [Math.cosh(t), Math.sinh(t)] : [1, t]);
export const place = (k, A, B, t) => { const [c, s] = run(k, A, B, t); return add(by(c, A), by(s, B)); };
export const speed = (k, A, B, t) => { const [c, s] = run(k, A, B, t); return add(by(-k * s, A), by(c, B)); };
/** Half axes of the ellipse A cos t + B sin t. */
export const halves = (A, B) => {
  const s = dot(A, A) + dot(B, B), d = 2 * Math.abs(area(A, B));
  return [(Math.sqrt(s + d) + Math.sqrt(Math.max(0, s - d))) / 2, Math.abs(Math.sqrt(s + d) - Math.sqrt(Math.max(0, s - d))) / 2];
};
/** A hand that means "at rest" or "along the line" gets it exactly, so that the words below can go by the true curve. */
export const rest = (v) => (len(v) < 0.03 ? [0, 0] : v);
export const snap = (A, B) => {
  const l = dot(A, A), b = rest(B);
  return l && Math.abs(area(A, b)) < 0.03 * Math.sqrt(l) ? rest(by(dot(A, b) / l, A)) : b;
};
const isFlat = (A, B) => Math.abs(area(A, B)) < 1e-9;
const still = (A, B) => len(A) + len(B) < 1e-9;
export const springWords = (A, B, t) => {
  const z = place(1, A, B, t), v = speed(1, A, B, t), [a, b] = halves(A, B);
  const sum = dot(A, A) + dot(B, B);
  return `$|z|^2 ${eq(dot(z, z), 2)}$ and $|z'|^2 ${eq(dot(v, v), 2)}$. Their sum is always ${val(sum, 2)}. ${still(A, B) ? "The ball stays in the centre." : isFlat(A, B) ? "The ball swings on a segment." : b < 0.03 * a ? "The ball runs round a very thin ellipse." : `The curve is ${val(2 * a, 2)} long and ${val(2 * b, 2)} wide.`}`;
};

/* The square of it, with the clock ds = |z|² dt. */
export const square = (z) => mul(z, z);
export const clock = (k, A, B, from, to, n = 200) => {
  const h = (to - from) / n, f = (t) => { const z = place(k, A, B, t); return dot(z, z); };
  return range(n).reduce((s, i) => s + (h / 6) * (f(from + i * h) + 4 * f(from + (i + 0.5) * h) + f(from + (i + 1) * h)), 0);
};
/** The part of the time from `from` to `end` around 0 in which the point stays within the square of half side r. */
export const visible = (k, A, B, from, end, r) => {
  const out = (t) => Math.max(...place(k, A, B, t).map(Math.abs)) > r;
  const edge = (to) => { for (let i = 1; i <= 400; i++) if (out((to * i) / 400)) return (to * (i - 1)) / 400; return to; };
  return [edge(from), edge(end)];
};
/** The times t at which the clock s has gone on by equal steps, from `from` to `to`. */
export const ticks = (k, A, B, from, to, m) => {
  const n = 1200, h = (to - from) / n, all = clock(k, A, B, from, to, n), out = [from];
  let s = 0, j = 1;
  for (let i = 0; i < n && j < m; i++) {
    const d = clock(k, A, B, from + i * h, from + (i + 1) * h, 1);
    while (j < m && s + d >= (all * j) / m) out.push(from + (i + ((all * j) / m - s) / d) * h), j++;
    s += d;
  }
  return out;
};
export const squareWords = (k, A, B) => {
  if (still(A, B) || (!k && len(B) < 1e-9)) return "Both points are at rest.";
  if (isFlat(A, B)) return "The point runs on a line through the centre, and its square on a line through the Sun.";
  if (k > 0) {
    const [a, b] = halves(A, B);
    return `Left the ellipse has the half axes ${val(a, 2)} and ${val(b, 2)}, and the pull comes from its centre. Right they are ${val((a * a + b * b) / 2, 2)} and ${val(a * b, 2)}, and the Sun is ${val((a * a - b * b) / 2, 2)} away from the centre.`;
  }
  if (!k) return "Left nothing pulls, and the point goes on evenly on a line. Right it bends around the Sun and is pulled.";
  const m = dot(B, B) - dot(A, A), a = say(len(A), 2), b = say(len(B), 2), none = Math.abs(m) < 1e-9;
  return `Left the point is pushed away from the centre. The first distance is $${a}$ and the first speed is ${none ? "the same number" : a === b ? `a little ${m > 0 ? "greater" : "less"}` : `$${b}$`}. ${none ? "Right the Sun has no strength. The point runs on a straight line, and it runs evenly if one counts the time by the small dots on the right." : m > 0 ? "Right it bends around the Sun and is pulled." : "Right it is pushed away by the Sun and bends the other way. No planet does this."}`;
};

/* The fountain. On Earth H = 1. Around the Sun at 0 the thrower is at (2, 0), and all orbits have a = 2, μ = 1. */
export const flat = (angle, x) => { const [p, q] = dir(angle); return (q / p) * x - (x * x) / (4 * p * p); };
/** The curve of a throw on Earth, as points, until it is `low` under the start or `wide` beside it. Its time s runs so that the height is 2s sin − s². */
export const thrown = (angle, low, wide, n = 100) => {
  const [p, q] = dir(angle), end = q + Math.sqrt(q * q + low);
  return range(n + 1).map((i) => (end * i) / n).map((s) => [2 * p * s, 2 * q * s - s * s]).filter(([x]) => Math.abs(x) <= wide);
};
export const flatFocus = (angle) => [Math.sin(2 * angle), -Math.cos(2 * angle)];
export const SUN = { r: 2, a: 2 };
/** The other focus for a throw from (r, 0) in the direction `angle`: mirror the direction from the Sun to the thrower in the line of the throw, and go 2a − r in the mirrored direction. */
export const sunFocus = (angle) => add([SUN.r, 0], by(2 * SUN.a - SUN.r, dir(2 * angle)));
/** The orbit with the foci 0 and f and the length 2a, as points. */
export const orbit = (f, a, n = 180) => range(n + 1).map((i) => {
  const u = dir((TAU * i) / n), q = (4 * a * a - dot(f, f)) / (4 * a);
  return by(q / (1 - dot(f, u) / (2 * a)), u);
});
/** `up`, `down`: is the throw at 90° or at −90° among them? On Earth they have no parabola, and around the Sun the throw at 90° gives the circle. */
const fociWords = (n, sun, up, down) => {
  if (n < 2 && down) return " This throw has no parabola and no focus.";
  if (n < 2) return !up ? " The small ring is a focus of its curve." : sun ? " Its curve is a circle, and both foci are in the Sun." : " This throw has no parabola and no focus. The short line marks its top. Near it lie the foci of the throws that are nearly vertical.";
  return ` Each small ring is a focus.${!up ? "" : sun ? " The ring around the Sun belongs to the circle." : down ? " The throws straight up and straight down have none. The short line marks the top of the first." : " The short line marks the top of the throw straight up, which has no focus."}`;
};
export const throwWords = (n, sun, foci, up, down) => `${n < 2 ? "One throw" : `${n} throws`}${sun ? " around the Sun" : ""}${n < 2 ? "" : ", all with the same speed"}.${sun && n > 1 ? " The opposite throws run through the same curves backwards." : ""}${foci ? fociWords(n, sun, up, down) : ""}`;

/* The disc of paper: the Sun in the centre, the edge at 2a = 10, the mark at (8, 0). */
export const DISC = { a: 5, c: 4, b: 3 };
export const fold = (g) => {
  const G = by(2 * DISC.a, dir(g)), F = [2 * DISC.c, 0], d = sub(G, F), r = (4 * DISC.a ** 2 - dot(F, F)) / (4 * DISC.a) / (1 - dot(F, dir(g)) / (2 * DISC.a));
  return { G, F, P: by(r, dir(g)), r, M: by(0.5, add(G, F)), d, v: by(1 / 18, [-d[1], d[0]]) };
};
/** The part of the crease that lies in the disc. */
export const crease = ({ M, d }) => {
  const u = by(1 / len(d), [-d[1], d[0]]), m = dot(M, u), R = 2 * DISC.a, s = Math.sqrt(m * m - dot(M, M) + R * R);
  return [add(M, by(-m - s, u)), add(M, by(-m + s, u))];
};
export const foldWords = (f, n) => `${n === 1 ? "One fold" : `${n} folds`}. The planet is ${val(f.r)} from the Sun. Its speed is ${val(len(f.v), 2)}, if it is $1$ at the nearest point.`;

/* The board on the cone h = |w|: h = q + e·x. */
export const lidR = (q, e, t) => { const d = 1 - e * Math.cos(t); return d > 1e-6 ? q / d : Infinity; };
/** `top`: the height up to which the cone is drawn. */
export const lidWords = (q, e, top) => {
  const near = q / (1 + e), more = e >= 1 || q / (1 - e) > top + 1e-9 ? ` Only the part up to the height $${say(top)}$ is drawn.` : "";
  if (e < 1e-6) return `The board is level, $${say(q, 2)}$ above the Sun.`;
  return `The board rises by $${say(e, 2)}$ for each unit. ${e < 1 ? `Its cut is closed. The smallest distance of the shadow from the Sun is ${val(near, 2)}, and the greatest is ${val(q / (1 - e), 2)}.` : `The cut runs away and does not close. The smallest distance of the shadow from the Sun is ${val(near, 2)}.`}${more}`;
};

/* The ellipse that turns: r = q / (1 − e cos κθ), with κ = m/100. */
export const gcd = (a, b) => (b ? gcd(b, a % b) : a);
export const rosette = (m, t) => 1 / (1 - 0.6 * Math.cos((m / 100) * t));
export const rounds = (m) => 100 / gcd(m, 100);
export const rosetteWords = (m, n) => (m === 100 ? "No second pull. The orbit is an ellipse and closes after one round." : `From one farthest point to the next the thread turns by ${val(36000 / m, 1)} degrees. ${n >= rounds(m) ? `The orbit has closed after ${rounds(m)} rounds.` : `${n === 1 ? "One round is" : `${n} rounds are`} drawn, and it has not closed yet.`}`);
