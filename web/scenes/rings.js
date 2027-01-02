// The subject of rings: one equation, x² + 1 = 0, and the places in which people have asked it.
// Whatever is gold is a root of minus one, and every root that is shown is found by calculating.
import { clamp, ease, hint, mix, past, seg, still, used } from "./engine.js";

const BACK = "#0B474E";
const INK = "#F3F5E7";
const GOLD = "#FFC72E";
const DIM = "#2C7076";
const SOFT = "#7FB3B0";
const PULL = "#FF9478";
const SKY = "#8EDCF2";
const DARK = "#052A2F";
const FACE = "Hanken, sans-serif";
const TAU = 2 * Math.PI;
const YEARS = [1572, 1801, 1843, 1847, 1897, 1905, 1921, 1960, 2024];
const upto = (n) => Array.from({ length: n }, (_, i) => i);

// ── Clocks ───────────────────────────────────────────────────────────────────────────────────
export const mod = (a, n) => ((a % n) + n) % n;
/** The roots of minus one on the clock with n hours. */
export const roots = (n) => upto(n).filter((x) => (x * x + 1) % n === 0);
export const factors = (n) => {
  const out = [];
  for (let p = 2; p * p <= n; p++) while (n % p === 0) {
    out.push(p);
    n /= p;
  }
  if (n > 1) out.push(n);
  return out;
};
const PRIMES = upto(60).filter((n) => n > 1 && factors(n).length === 1);
export const power = (a, e, n) => {
  let r = 1;
  for (a = mod(a, n); e; e = Math.floor(e / 2)) {
    if (e % 2) r = (r * a) % n;
    a = (a * a) % n;
  }
  return r;
};

// ── Hamilton's ring ──────────────────────────────────────────────────────────────────────────
export const times = ([a, b, c, d], [e, f, g, h]) => [
  a * e - b * f - c * g - d * h, a * f + b * e + c * h - d * g, a * g - b * h + c * e + d * f, a * h + b * g - c * f + d * e,
];
/** The half turn about u, or any part t of it, applied to a point. */
export const turned = (u, t, p) => {
  const [c, s] = [Math.cos((Math.PI * t) / 2), Math.sin((Math.PI * t) / 2)];
  const q = [c, ...u.map((v) => v * s)];
  return times(times(q, [0, ...p]), [c, ...u.map((v) => -v * s)]).slice(1);
};
/** Hours a and b with a² + b² = −1 on the clock with p hours. */
export const pair = (p) => {
  for (let a = 0; a < p; a++) for (let b = 0; b < p; b++) if ((a * a + b * b + 1) % p === 0) return [a, b];
  return null;
};
/** The table for a + bi + cj + dk. */
export const table = ([a, b, c, d], p) => {
  const [s, t] = pair(p);
  // i = (0 −1; 1 0), j = (s t; t −s), ij = (−t s; s t).
  return [a + c * s - d * t, -b + c * t + d * s, b + c * t + d * s, a - c * s + d * t].map((v) => mod(v, p));
};
export const ball = (p) => {
  const m = (p - 1) / 2;
  const side = upto(p).map((i) => i - m);
  return side.flatMap((b) => side.flatMap((c) => side.filter((d) => mod(b * b + c * c + d * d - 1, p) === 0).map((d) => [b, c, d])));
};

// ── Hensel's paths ───────────────────────────────────────────────────────────────────────────
/** The digits, from the right, of the root of minus one that ends with k; null where the path ends. */
export const path = (p, k, long) => {
  if ((k * k + 1) % p) return [];
  const digits = [k];
  let [a, q] = [BigInt(k), BigInt(p)];
  while (digits.length < long) {
    const t = upto(p).find((i) => ((a + q * BigInt(i)) ** 2n + 1n) % (q * BigInt(p)) === 0n);
    if (t === undefined) return [...digits, null];
    a += q * BigInt(t);
    q *= BigInt(p);
    digits.push(t);
  }
  return digits;
};
export const worth = (p, digits) => digits.reduceRight((s, d) => s * BigInt(p) + BigInt(d), 0n);

// ── The letter ───────────────────────────────────────────────────────────────────────────────
export const Q = 3329;
export const N = 256;
/** The product where x to the power 256 is −1. */
export const product = (f, g) => {
  const out = Array(N).fill(0);
  for (let i = 0; i < N; i++) {
    if (!f[i]) continue;
    for (let j = 0; j < N; j++) out[(i + j) % N] += i + j < N ? f[i] * g[j] : -f[i] * g[j];
  }
  return out.map((v) => mod(v, Q));
};
const add = (...all) => upto(N).map((i) => mod(all.reduce((s, f) => s + f[i], 0), Q));
export const small = () => upto(N).map(() => Math.floor(Math.random() * 3) - 1);
const any = () => upto(N).map(() => Math.floor(Math.random() * Q));
export const keys = () => {
  const [a, s, e] = [any(), small(), small()];
  return { a, s, b: add(product(s, a), e) };
};
export const lock = ({ a, b }, m) => {
  const [r, f, g] = [small(), small(), small()];
  return { c: add(product(r, a), f), d: add(product(r, b), g, m.map((v) => 1665 * v)) };
};
/** What is left when the secret is taken away: near 0 or near 1665. */
export const open = ({ c, d }, s) => add(d, product(s, c).map((v) => -v));
export const near = (v) => +(Math.min(v, Q - v) > Math.abs(v - 1665));
/** The numbers c for which x^(256/2^k) − c divides x^256 + 1. */
export const split = (k) => {
  let row = [Q - 1];
  for (let i = 0; i < k; i++) row = row.flatMap((c) => {
    // A root of c = 17^e is 17^(e/2).
    let [e, v] = [0, 1];
    while (v !== c) [e, v] = [e + 1, (v * 17) % Q];
    const r = power(17, e / 2, Q);
    return [r, Q - r];
  });
  return row;
};
const DRAWING = [
  "................", "......#########.", "......#.........", ".....##.........", ".....#.......#..", ".....#......##..", ".....#.....#.#..", "....##.......#..",
  "....#........#..", ".#..#..####..#..", "#.#.#........#..", "..###........#..", "...##........#..", "...#.......#####", "................", "................",
].join("").split("").map((v) => +(v === "#"));

// ── What follows from two equations ──────────────────────────────────────────────────────────
/** The second equation, what follows, and the ways up to a field: what is zero, how many elements are left, and where x is. */
export const SECOND = {
  eight: { says: "x = 8", why: "8² + 1 = 65", zero: 65, left: 65, ways: [[5, "x = 3"], [13, "x = 8"]] },
  three: { says: "x = 3", why: "3² + 1 = 10", zero: 10, left: 10, ways: [[2, "x = 1"], [5, "x = 3"]] },
  half: { says: "2x = 1", why: "4(x² + 1) = 1 + 4 = 5", zero: 5, left: 5, ways: [], x: "x = 3" },
  two: { says: "x² = 2", why: "x² + 1 = 3", zero: 3, left: 9, ways: [], x: "a + bx" },
  quart: { says: "x⁴ = 2", why: "x⁴ = (−1)² = 1", zero: 1, left: 1, ways: [] },
};

// ── Pens ─────────────────────────────────────────────────────────────────────────────────────
const minus = (s) => String(s).replace(/-/g, "−");
const RAISED = { "²": "2", "³": "3", "⁴": "4" };
const label = (g, text, x, y, px, colour = INK, weight = 400, align = "center", room = Infinity) => {
  // The typeface has no small raised figures of its own.
  if (/[²³⁴]/.test(text)) return rich(g, text.replace(/[²³⁴]/g, (c) => `^{${RAISED[c]}}`), x, y, px, colour, weight, align, room);
  g.font = `${weight} ${px}px ${FACE}`;
  const wide = g.measureText(text).width;
  if (wide > room) g.font = `${weight} ${(px * room) / wide}px ${FACE}`;
  g.textAlign = align;
  g.textBaseline = "alphabetic";
  g.fillStyle = colour;
  return g.fillText(text, x, y);
};
/** Words with powers, x^{256}. */
const rich = (g, text, x, y, px, colour = INK, weight = 400, align = "center", room = Infinity) => {
  const parts = text.split(/\^\{([^}]*)\}/);
  const font = (i, k) => (g.font = `${weight} ${px * k * (i % 2 ? 0.66 : 1)}px ${FACE}`);
  const wide = (k) => parts.reduce((s, t, i) => (font(i, k), s + g.measureText(t).width), 0);
  const k = Math.min(1, room / wide(1));
  let at = align === "center" ? x - wide(k) / 2 : x;
  g.textAlign = "left";
  g.textBaseline = "alphabetic";
  g.fillStyle = colour;
  parts.forEach((t, i) => {
    font(i, k);
    g.fillText(t, at, y - (i % 2 ? px * k * 0.38 : 0));
    at += g.measureText(t).width;
  });
};
const line = (g, points, colour, width, dash = []) => {
  g.beginPath();
  points.forEach((q, i) => (i ? g.lineTo(q[0], q[1]) : g.moveTo(q[0], q[1])));
  g.setLineDash(dash);
  g.strokeStyle = colour;
  g.lineWidth = width;
  g.lineJoin = g.lineCap = "round";
  g.stroke();
  g.setLineDash([]);
};
const dot = (g, x, y, r, colour, rim = "", wide = 2) => {
  g.beginPath();
  g.arc(x, y, r, 0, TAU);
  if (colour) {
    g.fillStyle = colour;
    g.fill();
  }
  if (!rim) return;
  g.strokeStyle = rim;
  g.lineWidth = wide;
  g.stroke();
};
const ringed = (g, x, y, r, colour, width) => dot(g, x, y, r, "", colour, width);
const box = (g, x, y, w, h, colour) => {
  g.fillStyle = colour;
  g.fillRect(x, y, w, h);
};
const faded = (g, alpha, f) => {
  if (alpha <= 0.01) return;
  g.save();
  g.globalAlpha *= Math.min(1, alpha);
  f();
  g.restore();
};
const say = ({ g, o, px }, text, x, y) => hint(g, `rings${o.seat}${o.part ?? ""}`, text, x, y, 1, PULL, `600 ${px * 0.95}px ${FACE}`);
const cross = (a, b) => [a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0]];
const unit = (v) => {
  const l = Math.hypot(...v) || 1;
  return v.map((x) => x / l);
};
/** The directions of i, j, k in the picture: three unit vectors at right angles. */
export const FRAME = (() => {
  const k = unit([0, 0.884, 0.467]);
  const i = [-0.8, -0.28, 0.53];
  const c = i.reduce((s, x, n) => s + x * k[n], 0);
  const first = unit(i.map((x, n) => x - c * k[n]));
  return [first, cross(k, first), k];
})();
/** A unit vector at right angles to the unit vector v, on the side of u. If u lies on the line of v, any one will do. */
export const beside = (u, v) => {
  for (const w of [u, [1, 0, 0], [0, 1, 0]]) {
    const c = w.reduce((s, x, i) => s + x * v[i], 0);
    const rest = w.map((x, i) => x - c * v[i]);
    if (Math.hypot(...rest) > 1e-3) return unit(rest);
  }
  return null;
};
const count = (n) => (n === 0 ? "no root" : n === 1 ? "one root" : `${n} roots`);
const dist = (p, q) => Math.hypot(p[0] - q[0], p[1] - q[1]);

export default {
  setup() {
    const o = this;
    Object.assign(o, {
      place: "line", x: 0.7, z: [0.75, 0.55], hour: null, angle: 0.4636, column: 8, clock: 65, pick: 0,
      // In the picture i points to the left and to the reader, j to the right, k upwards.
            root: unit([0.576, 0.628, 0.523]), u: unit([0.62, 0.55, 0.56]), v: unit([-0.35, 0.6, 0.72]), first: performance.now(),
      net: [5, 2], prime: 5, deep: 3, ball: 5, spin: 0.6, lean: 0.42, spot: null, second: "eight", step: 1, way: 0, n: 8,
      sheet: [...DRAWING], level: 1, cell: null, held: null,
    });
    const place = (p) => () => Object.assign(o, { place: p, hour: null });
    const net = (...v) => () => (o.net = v);
    const prime = (p) => () => Object.assign(o, { prime: p, deep: 3 });
    const cube = (p) => () => Object.assign(o, { ball: p, spot: null });
    const second = (s) => () => Object.assign(o, { second: s, step: 1, way: 0 });
    const lineAt = (n) => () => (o.n = n);
    const act = {
      line: place("line"), plane: place("plane"), five: place(5), seven: place(7), sixtyfive: place(65),
      four: () => (o.angle = Math.acos(4 / (10 * Math.sqrt(5))) / 3), nil: () => (o.angle = TAU / 12), twenty: () => (o.angle = Math.acos(20 / (10 * Math.sqrt(5))) / 3),
      ctwo: () => Object.assign(o, { clock: 5, pick: 0 }), cfour: () => Object.assign(o, { clock: 65, pick: 0 }), ceight: () => Object.assign(o, { clock: 1105, pick: 0 }),
      right: () => o.apart(Math.PI / 2), small: () => o.apart(Math.PI / 9),
      swap: () => Object.assign(o, { u: o.v, v: o.u, first: performance.now() }),
      hfive: net(5, 2), hother: net(5, 3), hten: net(10, 3), hsixtyfive: net(65, 8), hlast: net(65, 18),
      deeper: () => (o.deep = Math.min(7, o.deep + 1)), top: () => (o.deep = 1),
      pfive: prime(5), pthirteen: prime(13), ptwo: prime(2), pseven: prime(7),
      tthree: cube(3), tfive: cube(5), tseven: cube(7), televen: cube(11),
      eight: second("eight"), three: second("three"), half: second("half"), two: second("two"), quart: second("quart"),
      up: () => (o.step = Math.min(2, o.step + 1)), down: () => (o.step = Math.max(0, o.step - 1)), other: () => Object.assign(o, { way: 1 - o.way, step: 2 }),
      neight: lineAt(8), nseven: lineAt(7), nfive: lineAt(57), ntwelve: lineAt(12),
      send: () => o.post(), wrong: () => o.guess(), clean: () => Object.assign(o, { sheet: Array(N).fill(0), mail: null }),
      halve: () => (o.level = Math.min(7, o.level + 1)), whole: () => (o.level = 0),
    };
    o.el.addEventListener("click", (e) => act[e.target.closest?.("[data-do]")?.dataset.do]?.());
    const at = (e) => {
      const r = o.cv.getBoundingClientRect();
      return [e.clientX - r.left, e.clientY - r.top];
    };
    o.cv.addEventListener("pointerdown", (e) => {
      o.held = o.grip?.(at(e)) ?? null;
      if (!o.held) return;
      used[`rings${o.seat}${o.part ?? ""}`] = true;
      o.cv.setPointerCapture(e.pointerId);
      e.preventDefault();
    });
    o.cv.addEventListener("pointermove", (e) => {
      if (o.held) return typeof o.held === "function" && o.held(at(e));
      o.cv.style.cursor = o.over?.(at(e)) ? "pointer" : "";
      return undefined;
    });
    for (const end of ["pointerup", "pointercancel"]) o.cv.addEventListener(end, () => {
      o.held = null;
      o.drop?.();
    });
    o.cv.addEventListener("touchstart", (e) => o.held && e.preventDefault(), { passive: false });
    o.post();
  },
  /** Puts u at the given angle from v, on the side where it is. */
  apart(t) {
    const o = this;
        const w = beside(o.u, o.v);
    Object.assign(o, { u: o.v.map((x, i) => Math.cos(t) * x + Math.sin(t) * w[i]), first: performance.now() });
    // Both stay on the side that one sees.
    if (o.u[2] < 0.05) o.u = o.v.map((x, i) => Math.cos(t) * x - Math.sin(t) * w[i]);
  },
  post() {
    const o = this;
    o.key ??= keys();
    o.mail = lock(o.key, o.sheet);
    Object.assign(o, { read: open(o.mail, o.key.s).map(near), wrongly: false });
  },
  guess() {
    const o = this;
    if (!o.mail) o.post();
    Object.assign(o, { read: open(o.mail, small()).map(near), wrongly: true });
  },

  draw(p) {
    const o = this;
    const g = o.cv.getContext("2d");
    const ms = performance.now();
    const seat = Math.min(10, Math.round(p));
    g.setTransform(o.cv.width / o.w, 0, 0, o.cv.width / o.w, 0, 0);
    g.fillStyle = BACK;
    g.fillRect(0, 0, o.w, o.h);
    if (seat !== o.seat) Object.assign(o, { seat, held: null, grip: null, over: null, drop: null, part: null });
    const { x, y, w, h } = o.r;
    const top = o.narrow ? 0 : 62;
    const pen = { g, o, ms, narrow: o.narrow, px: o.narrow ? 14 : 18, b: { x, y: y + top, w, h: h - top } };
    if (!o.narrow) faded(g, Math.min(seg(p, 0.5, 1), 1 - seg(p, 9.4, 9.9)), () => timeline(g, p, x, y + 4, w));
    faded(g, seat === 10 && p > 10 ? 1 : clamp(1.35 - 2.7 * Math.abs(seat - p)), () => [places, shadows, clocks, balls, net, digits, cube, stairs, surface, letter, wall][seat](pen));
  },
};

const timeline = (g, p, x, y, w) => {
  const place = (year) => x + 24 + ((w - 48) * (year - 1572)) / (2024 - 1572);
  line(g, [[place(1572), y], [place(2024), y]], SOFT, 1.3);
  YEARS.forEach((year) => dot(g, place(year), y, 3, SOFT));
  const k = clamp(p - 1, 0, YEARS.length - 1);
  const i = Math.floor(k);
  const now = mix(YEARS[i], YEARS[Math.min(YEARS.length - 1, i + 1)], ease(k - i));
  dot(g, place(now), y, 7, INK);
  label(g, String(Math.round(now)), place(now), y + 32, 21, INK, 600);
};

// ── A clock ──────────────────────────────────────────────────────────────────────────────────
/** The hours on a circle, zero at the top; `marks` says which hours have a number. */
const face = (g, n, cx, cy, R, px, marks = () => true) => {
  const gold = new Set(roots(n));
  const at = (h, r = R) => [cx + r * Math.sin((TAU * h) / n), cy - r * Math.cos((TAU * h) / n)];
  ringed(g, cx, cy, R, DIM, 2);
  const size = clamp((TAU * R) / n / 3, 1, px * 0.45);
  for (let h = 0; h < n; h++) if (!gold.has(h)) dot(g, ...at(h), size, h ? SOFT : INK);
  for (const h of gold) dot(g, ...at(h), Math.max(size * 1.7, px * 0.42), GOLD);
  for (let h = 0; h < n; h++) if (marks(h) || gold.has(h)) {
    const [x, y] = at(h, R + px * (gold.has(h) ? 1.5 : 1.15));
    label(g, h, x, y + px * 0.34, px * (gold.has(h) ? 1 : 0.8), gold.has(h) ? GOLD : SOFT, gold.has(h) ? 600 : 400);
  }
  return at;
};

/** "= 1.25" if v is this number, "≈ 1.25" if it is rounded. */
const rounded = (v, digits) => `${Math.abs(v - Number(v.toFixed(digits))) < 1e-9 ? "=" : "≈"} ${v.toFixed(digits)}`;

// ── The first question, in five places ───────────────────────────────────────────────────────
const places = (pen) => {
  const { g, o, b, px } = pen;
  const cx = b.x + b.w / 2;
  const foot = b.y + b.h - px * 2.6;
  let told = "";
  let n = 0;
  if (o.place === "line") {
    const u = Math.min(b.w / 5, (b.h - px * 7) / 4.4);
    const y0 = foot - px * 3.4;
    const X = (x) => cx + x * u;
    const Y = (y) => y0 - y * u;
    line(g, [[X(-2.4), y0], [X(2.4), y0]], INK, 2);
    for (let k = -2; k <= 2; k++) {
      line(g, [[X(k), y0 - 5], [X(k), y0 + 5]], INK, 2);
      label(g, minus(k), X(k), y0 + px * 1.6, px * 0.9, SOFT);
    }
    line(g, upto(121).map((i) => (i - 60) / 33.4).map((x) => [X(x), Y(x * x + 1)]), SKY, 4);
    line(g, [[X(o.x), y0], [X(o.x), Y(o.x * o.x + 1)]], PULL, 2.5, [5, 6]);
    dot(g, X(o.x), y0, px * 0.6, PULL);
    dot(g, X(o.x), Y(o.x * o.x + 1), px * 0.45, SKY, BACK);
    o.over = (q) => Math.abs(q[1] - y0) < 40 || dist(q, [X(o.x), Y(o.x * o.x + 1)]) < 34;
    o.grip = (q) => {
      if (!o.over(q)) return null;
      // Two decimals, so that the number shown is the place of the point.
      const go = (z) => (o.x = Math.round(clamp((z[0] - cx) / u, -1.79, 1.79) * 100) / 100);
      go(q);
      return go;
    };
    told = minus(`x ${rounded(o.x, 2)},  x² + 1 ${rounded(o.x * o.x + 1, 2)}`);
    say(pen, "Pull the point", X(o.x) + (o.x > 0 ? -1 : 1) * px * 4.4, y0 - px * 0.9);
  } else if (o.place === "plane") {
    const u = Math.min(b.w / 4.6, (b.h - px * 7) / 3.9);
    const cy = b.y + 1.9 * u;
    const at = ([x, y]) => [cx + x * u, cy - y * u];
    line(g, [at([-2.2, 0]), at([2.2, 0])], DIM, 2);
    line(g, [at([0, -1.8]), at([0, 1.8])], DIM, 2);
    for (const k of [-2, -1, 1, 2]) label(g, minus(k), at([k, 0])[0], cy + px * 1.4, px * 0.85, SOFT);
    for (const k of [1, -1]) {
      dot(g, ...at([0, k]), px * 0.55, GOLD);
      label(g, k > 0 ? "i" : "−i", at([0, k])[0] + px * 1.2, at([0, k])[1] + px * 0.35, px * 1.15, GOLD, 600, "left");
    }
    const [x, y] = o.z;
    const w = [x * x - y * y + 1, 2 * x * y];
    line(g, [at([0, 0]), at(o.z)], PULL, 2);
    line(g, [at([0, 0]), at(w)], SKY, 2);
    dot(g, ...at(w), px * 0.45, SKY);
    dot(g, ...at(o.z), px * 0.6, PULL);
    label(g, "z", at(o.z)[0] + px, at(o.z)[1] - px * 0.5, px * 1.1, PULL, 600);
    label(g, "z² + 1", at(w)[0], at(w)[1] - px * 0.9, px, SKY, 600);
    o.over = (q) => dist(q, at(o.z)) < 40;
    o.grip = (q) => {
      if (!o.over(q)) return null;
      return (z) => {
        const v = [(z[0] - cx) / u, (cy - z[1]) / u];
        const l = Math.hypot(...v);
        const s = Math.min(1, 1.25 / l);
        o.z = v.map((c) => c * s);
        for (const k of [1, -1]) if (Math.hypot(o.z[0], o.z[1] - k) < 0.07) o.z = [0, k];
      };
    };
    const zero = Math.hypot(...w) < 0.005;
    told = zero ? "z² + 1 = 0" : `The distance of z² + 1 from 0 is about ${Math.hypot(...w).toFixed(2)}`;
    n = 2;
    say(pen, "Pull z", cx, b.y + px * 0.4);
  } else {
    const m = o.place;
    n = roots(m).length;
    const R = Math.min(b.w / 2 - px * 2.4, (foot - b.y) / 2 - px * 3);
    const cy = b.y + R + px * 1.6;
    const at = face(g, m, cx, cy, R, px, (h) => m < 20 || h % 5 === 0);
    const h = o.hour ?? (n ? roots(m)[0] : 2);
    const s = (h * h) % m;
    if (h !== s) line(g, [at(h, R * 0.94), at(s, R * 0.94)], PULL, 2.5);
    ringed(g, ...at(h), px * 0.75, PULL, 3);
    label(g, `${h} · ${h} = ${h * h}${h * h >= m ? ` = ${s}` : ""}`, cx, cy - px * 0.1, px * 1.35, INK, 600, "center", R * 1.5);
    label(g, mod(s + 1, m) ? `and 1 more is ${s + 1}` : "and 1 more is 0", cx, cy + px * 1.6, px, mod(s + 1, m) ? SOFT : GOLD, 400, "center", R * 1.5);
    const hourAt = (q) => mod(Math.round((Math.atan2(q[0] - cx, cy - q[1]) / TAU) * m), m);
    o.over = (q) => Math.abs(dist(q, [cx, cy]) - R) < px * 2.6;
    o.grip = (q) => {
      if (!o.over(q)) return null;
      const go = (z) => (o.hour = hourAt(z));
      go(q);
      return go;
    };
    told = m === 7 ? "None of the squares 0, 1, 2, 4 is 6" : `On ${m} hours, ${roots(m).join(", ").replace(/, (\d+)$/, " and $1")}`;
    say(pen, "Press an hour", cx, cy + R * 0.55);
  }
  label(g, count(n), cx, foot + px * 0.6, px * 1.7, n ? GOLD : INK, 600);
  label(g, told, cx, foot + px * 2.2, px, INK, 400, "center", b.w);
};

// ── 1572 ─────────────────────────────────────────────────────────────────────────────────────
/**
 * The equation x³ = 15x + c with c = 10√5 cos 3t, and its solutions. If c is almost a whole number, or almost one of the
 * two ends, t is moved to where it is exactly this. So the equation, the solutions and the drawing belong to one t.
 */
export const cubic = (angle) => {
  const end = 10 * Math.sqrt(5);
  const c = end * Math.cos(3 * angle);
  const whole = Math.round(c);
  const last = end - Math.abs(c) < 0.005;
  const exact = last || Math.abs(c - whole) < 0.005;
  let t = angle;
  if (exact) {
    const a = Math.acos(last ? Math.sign(c) : whole / end);
    // Of all angles with this c the nearest one.
    t = [a, -a].map((s) => (s + Math.round((3 * angle - s) / TAU) * TAU) / 3).sort((p, q) => Math.abs(p - angle) - Math.abs(q - angle))[0];
  }
  const sign = c < 0 ? "−" : "+";
  if (last) return { t, equation: `x³ = 15x ${sign} 10√5`, solutions: c > 0 ? "x = 2√5,  and twice x = −√5" : "x = −2√5,  and twice x = √5" };
  const roots = [0, 1, 2].map((k) => 2 * Math.sqrt(5) * Math.cos(t + (k * TAU) / 3)).sort((p, q) => q - p);
  const isWhole = (v) => Math.abs(v - Math.round(v)) < 1e-9;
  const said = [
    ...roots.filter(isWhole).map((v) => `x = ${Math.round(v) || 0}`),
    ...(roots.every(isWhole) ? [] : [`x ≈ ${roots.filter((v) => !isWhole(v)).map((v) => v.toFixed(3)).join(",  ")}`]),
  ];
  return {
    t,
    equation: exact ? `x³ = 15x ${whole < 0 ? "−" : "+"} ${Math.abs(whole)}` : `x³ = 15x + c,  c ≈ ${c.toFixed(3)}`,
    solutions: said.join(",  ").replace(/-/g, "−"),
  };
};
const shadows = (pen) => {
  const { g, o, b, px } = pen;
  const r = Math.sqrt(5);
  const u = Math.min(b.w / 9.9, (b.h - px * 7) / 5.4);
  const [cx, cy] = [b.x + b.w / 2, b.y + 2.7 * u];
  const at = (x, y) => [cx + x * u, cy - y * u];
  line(g, [at(-4.9, 0), at(4.9, 0)], INK, 2);
  for (let k = -4; k <= 4; k++) line(g, [[cx + k * u, cy - 4], [cx + k * u, cy + 4]], INK, 1.5);
  ringed(g, cx, cy, r * u, SOFT, 1.5);
  const found = [];
  const now = cubic(o.angle);
  for (const k of [2, 1, 0]) {
    const t = now.t + (k * TAU) / 3;
    const [x, y] = [r * Math.cos(t), r * Math.sin(t)];
    found.push(2 * x);
    faded(g, k ? 0.62 : 1, () => {
      line(g, [at(x, y), at(2 * x, 0), at(x, -y)], k ? SOFT : SKY, k ? 1.5 : 2.5, [5, 6]);
      line(g, [at(0, 0), at(x, y)], k ? SOFT : PULL, k ? 1.5 : 3);
      line(g, [at(0, 0), at(x, -y)], k ? SOFT : SKY, k ? 1.5 : 3);
    });
    dot(g, ...at(x, y), px * (k ? 0.42 : 0.62), PULL);
    if (!k) {
      dot(g, ...at(x, -y), px * 0.42, SKY);
      const side = x < 0 ? -1 : 1;
      label(g, "u", at(x, y)[0] + side * px * 1.1, at(x, y)[1] - px * 0.6, px * 1.2, PULL, 600);
      label(g, "v", at(x, -y)[0] + side * px * 1.1, at(x, -y)[1] + px * 1.1, px * 1.2, SKY, 600);
    }
  }
  found.forEach((x) => dot(g, ...at(x, 0), px * 0.48, INK, BACK));
  dot(g, ...at(0, 1), px * 0.4, GOLD);
  dot(g, ...at(0, -1), px * 0.4, GOLD);
  label(g, "√−1", at(0, 1)[0] + px * 0.7, at(0, 1)[1] - px * 0.4, px * 0.95, GOLD, 600, "left");
  const y = cy + 2.7 * u + px * 1.8;
  label(g, minus(now.equation), cx, y, px * 1.7, INK, 600, "center", b.w);
  label(g, now.solutions, cx, y + px * 1.8, px * 1.05, INK, 400, "center", b.w);
  o.over = (q) => Math.abs(dist(q, [cx, cy]) - r * u) < 34;
  o.grip = (q) => {
    if (!o.over(q)) return null;
    const angle = (z) => Math.atan2(cy - z[1], z[0] - cx);
    // The nearest of the three points comes along.
    const turn = Math.round((angle(q) - o.angle) / (TAU / 3)) * (TAU / 3);
    const slip = angle(q) - o.angle - turn;
    return (z) => (o.angle = angle(z) - turn - slip);
  };
  say(pen, "Pull u", cx, b.y - px * 0.1);
};

// ── 1801 ─────────────────────────────────────────────────────────────────────────────────────
const clocks = (pen) => {
  pen.o.part = past(pen.o, "clock") > 0 ? "b" : null;
  (pen.o.part ? manyRoots : loom)(pen);
};
const loom = (pen) => {
  const { g, o, b, px, narrow } = pen;
  const rows = PRIMES.slice(0, 13);
  const cols = narrow ? 22 : 31;
  const s = (b.w - px * 2.4) / cols;
  const sy = Math.min(s * 1.7, (b.h - px * 6) / rows.length);
  const half = Math.min(s, sy) * 0.36;
  const x0 = b.x + (b.w - s * cols - px * 2.2) / 2 + px * 2.2;
  const y0 = b.y + px * 1.2;
  const tall = sy * rows.length;
  const c = Math.min(o.column, cols - 1);
  box(g, x0 + c * s, y0, s, tall, DIM);
  rows.forEach((p, j) => {
    const y = y0 + (j + 0.5) * sy;
    const none = p % 4 === 3;
    label(g, p, x0 - px * 0.7, y + px * 0.34, Math.min(px * 0.95, sy * 0.95), none ? SOFT : INK, none ? 400 : 600, "right");
    line(g, [[x0, y], [x0 + s * cols, y]], none ? "#1B5A60" : DIM, 1.5);
    for (let x = 0; x < cols; x++) if ((x * x + 1) % p === 0) box(g, x0 + (x + 0.5) * s - half, y - half, 2 * half, 2 * half, GOLD);
  });
  for (let x = 0; x < cols; x += 5) label(g, x, x0 + (x + 0.5) * s, y0 + tall + px * 1.1, px * 0.8, SOFT);
  const v = c * c + 1;
  const f = factors(v);
  const y = y0 + tall + px * 3.6;
  label(g, `${c}² + 1 = ${v}${f.length > 1 ? ` = ${f.join(" · ")}` : ""}`, b.x + b.w / 2, y, px * 1.5, INK, 600, "center", b.w);
  o.over = (q) => q[0] > x0 && q[0] < x0 + s * cols && q[1] > y0 && q[1] < y0 + tall;
  o.grip = (q) => {
    if (!o.over(q)) return null;
    const go = (z) => (o.column = clamp(Math.floor((z[0] - x0) / s), 0, cols - 1));
    go(q);
    return go;
  };
  say(pen, "Press a column", x0 + (s * cols) / 2, b.y);
};
const manyRoots = (pen) => {
  const { g, o, b, px } = pen;
  const n = o.clock;
  const all = roots(n);
  const R = Math.min(b.w / 2 - px * 3, (b.h - px * 6) / 2);
  const [cx, cy] = [b.x + b.w / 2, b.y + R + px * 1.4];
  const at = face(g, n, cx, cy, R, px, (h) => n < 20 || (n === 65 && h % 5 === 0));
  const k = all[o.pick % all.length];
  ringed(g, ...at(k), px * 0.8, PULL, 3);
  if (n === 65) {
    // The hours of 65 as pairs: a column for each hour of 13, a row for each hour of 5.
    const s = (R * 1.62) / 14;
    const [x0, y0] = [cx - s * 6, cy - s * 2.1];
    for (let i = 0; i < 13; i++) label(g, i, x0 + (i + 0.5) * s, y0 - s * 0.3, s * 0.42, [5, 8].includes(i) ? GOLD : SOFT, 600);
    for (let j = 0; j < 5; j++) label(g, j, x0 - s * 0.35, y0 + (j + 0.66) * s, s * 0.42, [2, 3].includes(j) ? GOLD : SOFT, 600);
    for (let h = 0; h < 65; h++) {
      const [x, y] = [x0 + (h % 13) * s, y0 + (h % 5) * s];
      const on = all.includes(h);
      box(g, x + 1, y + 1, s - 2, s - 2, on ? GOLD : DIM);
      label(g, h, x + s / 2, y + s * 0.66, s * 0.42, on ? DARK : INK, on ? 600 : 400);
      if (h === k) {
        g.strokeStyle = PULL;
        g.lineWidth = 3;
        g.strokeRect(x + 1, y + 1, s - 2, s - 2);
      }
    }
    label(g, "across: the hour on 13,  down: the hour on 5", cx, y0 + s * 6, px * 0.85, SOFT, 400, "center", R * 1.5);
  } else label(g, factors(n).join(" · "), cx, cy + px * 0.6, px * 2.2, INK, 600);
  const y = cy + R + px * 3.4;
  label(g, `${count(all.length)} on ${n} hours`, cx, y, px * 1.5, GOLD, 600);
  label(g, `${k}² + 1 = ${k * k + 1} = ${(k * k + 1) / n} · ${n}`, cx, y + px * 1.5, px, INK, 400);
  const nearest = (q) => all.map((h, i) => [dist(q, at(h)), i]).sort((p, r) => p[0] - r[0])[0];
  o.over = (q) => nearest(q)[0] < 30;
  o.grip = (q) => {
    if (!o.over(q)) return null;
    o.pick = nearest(q)[1];
    return true;
  };
  say(pen, "Press a root", cx, cy + R * 0.7);
};

// ── 1843 ─────────────────────────────────────────────────────────────────────────────────────
const balls = (pen) => {
  const { g, o, b, px, ms } = pen;
  o.part = past(o, "halves") > 0 ? "b" : null;
  const R = Math.min(b.w / 2 - px * 2, (b.h - px * 6) / 2);
  const [cx, cy] = [b.x + b.w / 2, b.y + R + px * 0.8];
  const at = (v) => [cx + v[0] * R, cy - v[1] * R];
  const both = Boolean(o.part);
  const grad = g.createRadialGradient(cx - R * 0.35, cy - R * 0.45, R * 0.1, cx, cy, R);
  grad.addColorStop(0, "rgba(255,199,46,.34)");
  grad.addColorStop(1, "rgba(255,199,46,.12)");
  dot(g, cx, cy, R, grad, GOLD, 2);
  // Many roots, evenly spread, so that the surface can be seen. In front they are brighter.
  const spin = still ? 0.3 : ms / 14000;
  for (let i = 0; i < 420; i++) {
    const h = 1 - (2 * i + 1) / 420;
    const t = i * 2.39996 + spin;
    const s = Math.sqrt(1 - h * h);
    const v = [s * Math.cos(t), h, s * Math.sin(t)];
    const w = [v[0], v[1] * 0.94 - v[2] * 0.34, v[1] * 0.34 + v[2] * 0.94];
    faded(g, (w[2] > 0 ? 0.75 : 0.2) * (both ? 0.4 : 1), () => dot(g, ...at(w), w[2] > 0 ? 2.4 : 1.6, GOLD));
  }
  const grab = (names) => {
    const nearest = (q) => names.map((k) => [dist(q, at(o[k])), k]).sort((p, r) => p[0] - r[0])[0];
    o.over = (q) => nearest(q)[0] < 40;
    o.grip = (q) => {
      const [d, k] = nearest(q);
      if (d > 40) return null;
      return (z) => {
        const v = [(z[0] - cx) / R, (cy - z[1]) / R];
        const l = Math.max(1, Math.hypot(...v) / 0.995);
        const [x, y] = v.map((c) => c / l);
        o[k] = [x, y, Math.sqrt(Math.max(0, 1 - x * x - y * y))];
        if (both) o.first = performance.now();
      };
    };
  };
  const y = cy + R + px * 2.6;
  if (!both) {
    // The axes of i, j, k in the picture.
        FRAME.forEach((f, i) => {
      line(g, [[cx, cy], at(f)], SOFT, 2);
      dot(g, ...at(f), px * 0.4, INK);
      label(g, "ijk"[i], at(f)[0] + (i === 0 ? -1 : i === 1 ? 1 : 0) * px, at(f)[1] - px * (i === 2 ? 0.7 : 0.4), px * 1.15, INK, 600);
    });
    line(g, [[cx, cy], at(o.root)], PULL, 2.5);
    dot(g, ...at(o.root), px * 0.62, GOLD, PULL, 3);
        const q = FRAME.map((e) => e.reduce((s, c, i) => s + c * o.root[i], 0));
    label(g, minus(`q ≈ ${q.map((c, i) => `${i && c >= -0.0049 ? "+ " : c < -0.0049 ? (i ? "- " : "-") : ""}${Math.abs(c).toFixed(2)}${"ijk"[i]}`).join(" ")}`), cx, y, px * 1.25, INK, 600, "center", b.w);
    label(g, "q² = −1", cx, y + px * 1.7, px * 1.25, GOLD, 600);
    grab(["root"]);
    say(pen, "Pull the root", cx, b.y - px * 0.2);
    return;
  }
  // The block: about v first, then about u, then a rest.
    const t = still ? 2.3 : ((ms - o.first) / 1500) % 3.6;
  const [first, then] = [ease(clamp(t)), ease(clamp(t - 1.25))];
  const block = (move, alpha) => faded(g, alpha, () => brick(g, (p) => {
    const q = move(p);
    return [cx + q[0] * R, cy - q[1] * R, q[2]];
  }));
  block((p) => p, 0.22);
  block((p) => turned(o.u, then, turned(o.v, first, p)), 1);
  for (const [k, on] of [["v", t < 1.1], ["u", t >= 1.1 && t < 2.35]]) {
    const v = o[k];
    line(g, [at(v), at(v.map((c) => c * 0.62))], on ? GOLD : SOFT, on ? 4 : 2);
    line(g, [at(v.map((c) => -c)), at(v.map((c) => -c * 0.62))], on ? GOLD : DIM, on ? 3 : 1.5);
    dot(g, ...at(v), px * 0.62, GOLD, on ? INK : PULL, 3);
    label(g, k, at(v)[0] + px, at(v)[1] - px * 0.7, px * 1.25, INK, 600);
  }
  const angle = (Math.acos(clamp(o.u.reduce((s, c, i) => s + c * o.v[i], 0), -1, 1)) * 360) / TAU;
  label(g, `From v to u: ${Math.round(angle)}°`, cx, y, px * 1.1, INK, 400);
  label(g, `The block in the end: ${Math.round(2 * angle)}°`, cx, y + px * 1.7, px * 1.25, INK, 600);
  grab(["u", "v"]);
  say(pen, "Pull u and v", cx, b.y - px * 0.2);
};
/** A block with sides of six colours, so that one sees how it lies. */
const brick = (g, put) => {
  const s = [0.34, 0.22, 0.13];
  const sides = [[0, 1, "#F3F5E7"], [0, -1, "#B9C9BD"], [1, 1, "#8EDCF2"], [1, -1, "#4C9FB8"], [2, 1, "#FF9478"], [2, -1, "#C45C45"]];
  sides
    .map(([k, sign, colour]) => {
      const [i, j] = [(k + 1) % 3, (k + 2) % 3];
      const c = [[1, 1], [-1, 1], [-1, -1], [1, -1]].map(([p, q]) => {
        const v = [0, 0, 0];
        v[k] = sign * s[k];
        v[i] = p * s[i];
        v[j] = q * s[j];
        return put(v);
      });
      return { c, colour, z: c.reduce((t, v) => t + v[2], 0) };
    })
    .sort((a, b) => a.z - b.z)
    .forEach(({ c, colour }) => {
      g.beginPath();
      c.forEach((v, i) => (i ? g.lineTo(v[0], v[1]) : g.moveTo(v[0], v[1])));
      g.closePath();
      g.fillStyle = colour;
      g.fill();
      g.strokeStyle = DARK;
      g.lineWidth = 1.5;
      g.lineJoin = "round";
      g.stroke();
    });
};

// ── 1847 ─────────────────────────────────────────────────────────────────────────────────────
const tone = (h, n) => `hsl(${168 + (182 * h) / n} ${46 + 14 * (h % 2)}% ${n > 20 ? 44 + 7 * (h % 4) : 50}%)`;
const name = (a, b) => minus(b ? `${a || ""}${a && b > 0 ? "+" : ""}${b === 1 ? "" : b === -1 ? "-" : b}x` : String(a));
/** The same for a line of words. */
const spaced = (a, b) => (a && b ? name(a, b).replace(/(.)([+−])/, "$1 $2 ") : name(a, b));
const net = (pen) => {
  const { g, o, b, px, narrow } = pen;
  const [n, k] = o.net;
  const on = past(o, "net") > 0;
  const white = past(o, "white") > 0;
  const u = clamp(b.w / (narrow ? 11 : 15), 28, 46);
  const w = Math.floor((b.w / u - 0.6) / 2);
  const h = Math.floor(((b.h - px * 6) / u - 0.4) / 2);
  const [cx, cy] = [b.x + b.w / 2, b.y + (h + 0.5) * u];
  const at = (a, c) => [cx + a * u, cy - c * u];
  g.save();
  g.beginPath();
  g.rect(cx - (w + 0.5) * u, cy - (h + 0.5) * u, (2 * w + 1) * u, (2 * h + 1) * u);
  g.clip();
  if (on) {
    // The shortest dot that goes to zero, and the net of its multiples.
    let s = null;
    for (let a = -9; a <= 9; a++) for (let c = 0; c <= 9; c++) if ((a || c) && mod(a + c * k, n) === 0 && (!s || a * a + c * c < s[0] * s[0] + s[1] * s[1])) s = [a, c];
    // The one with both numbers positive is the easiest to read.
    for (let i = 0; i < 3 && !(s[0] > 0 && s[1] >= 0); i++) s = [s[1], -s[0]];
    o.short = s;
    faded(g, white ? 1 : 0.35, () => {
      for (let i = -14; i <= 14; i++) {
        const [p, q] = [[i * s[0], i * s[1]], [-i * s[1], i * s[0]]];
        line(g, [at(p[0] - 14 * -s[1], p[1] - 14 * s[0]), at(p[0] + 14 * -s[1], p[1] + 14 * s[0])], INK, white ? 2 : 1);
        line(g, [at(q[0] - 14 * s[0], q[1] - 14 * s[1]), at(q[0] + 14 * s[0], q[1] + 14 * s[1])], INK, white ? 2 : 1);
      }
      if (!white) return;
      g.beginPath();
      [[0, 0], s, [s[0] - s[1], s[1] + s[0]], [-s[1], s[0]]].forEach((v, i) => (i ? g.lineTo(...at(...v)) : g.moveTo(...at(...v))));
      g.closePath();
      g.fillStyle = "rgba(243,245,231,.2)";
      g.fill();
    });
  }
  for (let a = -w; a <= w; a++)
    for (let c = -h; c <= h; c++) {
      const t = mod(a + c * k, n);
      const root = a === 0 && c === 1;
      const r = u * (on ? 0.33 : 0.13);
      const [x, y] = at(a, c);
      dot(g, x, y, root ? u * 0.36 : r, root ? GOLD : !on ? SOFT : t ? tone(t, n) : INK, on && !t ? DARK : "", 1.5);
      if (on && u > 27) label(g, t, x, y + u * 0.12, u * (n > 20 ? 0.29 : 0.34), root || !t ? DARK : "#fff", 600);
      else if (!on && Math.abs(a) < 4 && Math.abs(c) < 4 && u > 34) label(g, name(a, c), x, y - u * 0.2, u * 0.27, root ? GOLD : SOFT, root ? 600 : 400);
    }
  g.restore();
  const y = cy + (h + 0.5) * u + px * 2;
  const mark = o.spot2 && on ? o.spot2 : null;
  if (!on) {
    label(g, "x² = −1", cx, y, px * 1.5, GOLD, 600);
    label(g, "The ring G: all a + bx with whole a and b", cx, y + px * 1.6, px, INK, 400, "center", b.w);
  } else if (white) {
    const s = o.short;
    label(g, `${n} = ${Math.abs(s[0])}² + ${Math.abs(s[1])}²`, cx, y, px * 1.6, INK, 600);
    label(g, `The white dots are the multiples of ${spaced(...s)}`, cx, y + px * 1.6, px, INK, 400, "center", b.w);
  } else {
    label(g, `x goes to ${k}, and ${k}² = ${k * k} = −1`, cx, y, px * 1.35, GOLD, 600, "center", b.w);
    const [a, c] = mark ?? [2, 1];
    const v = a + c * k;
    label(g, `${spaced(a, c)} goes to ${minus(v)}${v < 0 || v >= n ? ` = ${mod(v, n)}` : ""}`, cx, y + px * 1.6, px, INK, 400, "center", b.w);
    ringed(g, ...at(a, c), u * 0.44, PULL, 3);
  }
  const cell = (q) => [Math.round((q[0] - cx) / u), Math.round((cy - q[1]) / u)];
  o.over = (q) => on && !white && Math.abs(cell(q)[0]) <= w && Math.abs(cell(q)[1]) <= h;
  o.grip = (q) => {
    if (!o.over(q)) return null;
    o.spot2 = cell(q);
    return true;
  };
  if (on && !white) say(pen, "Press a dot", cx, b.y - px * 0.4);
};

// ── 1897 ─────────────────────────────────────────────────────────────────────────────────────
const digits = (pen) => {
  const { g, o, b, px, narrow } = pen;
  const p = o.prime;
  const begin = roots(p);
  const rows = 7;
  const s = Math.min((b.h - px * 6) / rows, narrow ? 48 : 70);
  const side = narrow ? 0 : px * 5.6;
  const wide = b.w - side;
  const x0 = b.x + side;
  const Y = (r) => b.y + px * 0.6 + r * s;
  const tall = s * 0.52;
  /** A row of p hours in the space from x to x + w, with the gold one; gives back where that is. */
  const row = (r, x, w, gold) => {
    const c = w / p;
    for (let t = 0; t < p; t++) {
      const on = gold.includes(t);
      box(g, x + t * c + 1, Y(r), c - 2, tall, on ? GOLD : DIM);
      if (c > 15 || on) label(g, t, x + (t + 0.5) * c, Y(r) + tall * 0.68, Math.min(tall * 0.6, c * 0.62), on ? DARK : INK, on ? 600 : 400);
    }
    return (t) => [x + t * c, x + (t + 1) * c];
  };
  const show = Math.max(1, o.deep);
  const known = Math.max(1, ...begin.map((k) => path(p, k, rows).length));
  if (side) for (let r = 0; r < Math.min(show, known); r++) label(g, `${p ** (r + 1)} hours`, x0 - px * 0.7, Y(r) + tall * 0.7, px * 0.85, SOFT, 400, "right", side - px);
  const top = row(0, x0 + wide * 0.18, wide * 0.64, begin);
  const each = wide / Math.max(1, begin.length);
  begin.forEach((k, i) => {
    let from = top(k);
    const all = path(p, k, rows);
    const [x, w] = [x0 + i * each + each * 0.04, each * 0.92];
    for (let r = 1; r < show && r < all.length; r++) {
      const at = row(r, x, w, all[r] === null ? [] : [all[r]]);
      faded(g, 0.3, () => {
        g.beginPath();
        g.moveTo(from[0], Y(r - 1) + tall);
        g.lineTo(from[1], Y(r - 1) + tall);
        g.lineTo(x + w, Y(r));
        g.lineTo(x, Y(r));
        g.closePath();
        g.fillStyle = GOLD;
        g.fill();
      });
      if (all[r] === null) break;
      from = at(all[r]);
    }
    const got = all.slice(0, show).filter((d) => d !== null);
    const y = Math.min(Y(Math.min(show, known)) + px * 1.4, b.y + b.h - px * 3);
    const sep = p > 10 ? " · " : " ";
    label(g, `${all.length === rows && all.at(-1) !== null ? "…" + sep : ""}${[...got].reverse().join(sep)}`, x + w / 2, y, px * (p > 10 ? 1.2 : 1.6), GOLD, 600, "center", w);
    label(g, `${got.length < show || all[show - 1] === null ? "ends at " : ""}hour ${worth(p, got)}`, x + w / 2, y + px * 1.6, px, INK, 400, "center", w);
  });
  const y = Y(1) + px * 1.4;
  if (!begin.length) label(g, `No root on the clock with ${p} hours`, x0 + wide / 2, y, px * 1.3, INK, 600, "center", wide);
  o.over = o.grip = null;
};

// ── 1905 ─────────────────────────────────────────────────────────────────────────────────────
const cube = (pen) => {
  const { g, o, b, px, ms, narrow } = pen;
  const p = o.ball;
  const m = (p - 1) / 2;
  o.balls ??= {};
  const gold = (o.balls[p] ??= ball(p));
  const foot = px * (narrow ? 5.6 : 6.4);
  const size = Math.min(b.w, b.h - foot) / 1.78;
  const [cx, cy] = [b.x + b.w / 2, b.y + (b.h - foot) / 2];
  if (!still && o.held !== null) o.at0 = ms;
  if (!still && !o.held) o.spin += clamp((ms - (o.was ?? ms)) / 1000, 0, 0.1) * 0.14;
  o.was = ms;
  const [ca, sa, cb, sb] = [Math.cos(o.spin), Math.sin(o.spin), Math.cos(o.lean), Math.sin(o.lean)];
  const see = ([x, y, z]) => {
    // k upwards; the reader stands in front and a little above.
    const [X, Z] = [x * ca - y * sa, x * sa + y * ca];
    const k = size / p;
    return [cx + X * k, cy - (z * cb - Z * sb) * k, z * sb + Z * cb];
  };
  const corners = [[-1, -1], [1, -1], [1, 1], [-1, 1]].map((v) => v.map((c) => c * (m + 0.5)));
  for (const z of [-(m + 0.5), m + 0.5]) line(g, [...corners, corners[0]].map(([x, y]) => see([x, y, z])), DIM, 1.5);
  for (const [x, y] of corners) line(g, [see([x, y, -(m + 0.5)]), see([x, y, m + 0.5])], DIM, 1.5);
  const golden = new Set(gold.map(String));
  const all = [];
  for (let x = -m; x <= m; x++) for (let y = -m; y <= m; y++) for (let z = -m; z <= m; z++) all.push({ v: [x, y, z], s: see([x, y, z]), on: golden.has(String([x, y, z])) });
  all.sort((s, t) => s.s[2] - t.s[2]);
  const R = clamp(size / p / 5.5, 3, 15);
  const spot = o.spot ?? gold[Math.floor(gold.length / 3)];
  for (const { v, s, on } of all) {
    const depth = clamp(0.5 + s[2] / (2.6 * (m + 0.5)));
    faded(g, 0.45 + 0.55 * depth, () => dot(g, s[0], s[1], on ? R * (0.75 + 0.35 * depth) : Math.max(1.3, R * 0.22), on ? GOLD : SOFT, on ? DARK : "", 1));
    if (String(v) === String(spot)) ringed(g, s[0], s[1], R * 1.7, PULL, 3);
  }
  const near2 = (q) => all.filter((e) => e.on).map((e) => [dist(q, e.s) - e.s[2] * 0.01, e.v]).sort((s, t) => s[0] - t[0])[0];
  const y = b.y + b.h - foot + px * 1.7;
  const word = spot.map((c, i) => (c ? `${c < 0 ? "- " : "+ "}${Math.abs(c) === 1 ? "" : Math.abs(c)}${"ijk"[i]}` : "")).filter(Boolean).join(" ").replace(/^\+ /, "").replace(/^- /, "-");
  label(g, `${gold.length} on the ball with ${p} hours`, cx, y, px * 1.35, GOLD, 600);
  label(g, minus(`q = ${word},   q² = −1`), cx - px * 3.2, y + px * 2.6, px * 1.1, INK, 400);
  const T = table([0, ...spot], p);
  const tx = cx + px * 8;
  T.forEach((v, i) => label(g, v, tx + (i % 2 ? 1 : -1) * px * 0.9, y + px * (i < 2 ? 1.95 : 3.35), px * 1.1, INK, 600));
  for (const s of [-1, 1]) line(g, [[tx + s * px * 1.6, y + px], [tx + s * px * 2, y + px], [tx + s * px * 2, y + px * 3.7], [tx + s * px * 1.6, y + px * 3.7]], INK, 1.5);
  o.over = (q) => Math.abs(q[0] - cx) < size && Math.abs(q[1] - cy) < size * 0.85;
  o.grip = (q) => {
    if (!o.over(q)) return null;
    let [last, far] = [q, 0];
    o.drop = () => {
      o.drop = null;
      const hit = near2(q);
      if (far < 6 && hit[0] < 26) o.spot = hit[1];
    };
    return (z) => {
      far += dist(z, last);
      o.spin += (z[0] - last[0]) / 160;
      o.lean = clamp(o.lean + (z[1] - last[1]) / 220, -0.2, 1.4);
      last = z;
    };
  };
  say(pen, "Turn it", cx, b.y);
};

// ── 1921 ─────────────────────────────────────────────────────────────────────────────────────
const stairs = (pen) => {
  const { g, o, b, px, narrow } = pen;
  const e = SECOND[o.second];
  const cx = b.x + b.w / 2;
  const big = px * (narrow ? 1.5 : 1.9);
  label(g, "x² + 1 = 0", cx - b.w * 0.2, b.y + big * 0.9, big, GOLD, 600);
  label(g, e.says, cx + b.w * 0.2, b.y + big * 0.9, big, PULL, 600);
  label(g, e.why, cx, b.y + big * 2.2, px * 1.05, SOFT);
  label(g, `so ${e.zero} = 0`, cx, b.y + big * 3.5, big * 1.05, INK, 600);
    // The steps: the first equation alone, both, and a way further up if there is one. Each step names what is asked there; what follows from it stands above.
  const steps = [{ zero: "x² + 1 = 0", left: "endlessly many" }];
    if (e.left === 1) steps.push({ zero: `and ${e.says}`, left: "one: everything is 0", nothing: true });
  else {
        steps.push({ zero: `and ${e.says}`, left: `${e.left}`, x: e.x, field: !e.ways.length });
    if (e.ways.length) steps.push({ zero: `and ${e.ways[o.way][0]} = 0`, left: `${e.ways[o.way][0]}`, x: e.ways[o.way][1], field: true });
  }
  const now = Math.min(o.step, steps.length - 1);
  o.walk = still || o.walk === undefined ? now : mix(o.walk, now, 0.12);
  const y1 = b.y + b.h - px * 1.2;
  const y0 = b.y + big * 5.4;
  const w = b.w / steps.length;
  const rise = (y1 - y0 - px * 6.4) / 2.3;
  const top = (i) => y1 - px * 5.6 - rise * i;
  steps.forEach((s, i) => {
    const x = b.x + i * w;
    box(g, x, top(i), w - 3, y1 - top(i), i === now ? DIM : "#165960");
    box(g, x, top(i), w - 3, 4, i === now ? INK : SOFT);
    const y = top(i) + px * 1.7;
    label(g, s.zero, x + w / 2, y, px * 1.1, INK, 600, "center", w - 14);
    label(g, "elements left", x + w / 2, y + px * 1.5, px * 0.85, SOFT, 400, "center", w - 14);
    label(g, s.left, x + w / 2, y + px * 2.8, px * (i && s.left.length < 4 ? 1.35 : 0.95), INK, 600, "center", w - 14);
    if (s.field) label(g, "a field", x + w / 2, y + px * 4, px * 0.95, SKY, 600, "center", w - 14);
  });
  // The root goes up the stairs, and has a name on each.
  const i = Math.floor(o.walk);
  const f = o.walk - i;
  const X = b.x + (o.walk + 0.5) * w;
  const Yy = mix(top(i), top(Math.min(steps.length - 1, i + 1)), f) - px * 1.05 - Math.sin(Math.PI * f) * px * 2;
    if (steps[now].nothing) ringed(g, X, Yy, px * 0.8, GOLD, 2.5);
  else dot(g, X, Yy, px * 0.85, GOLD);
  const called = now === 0 ? "x" : steps[now].nothing ? "x = 0" : (steps[now].x ?? e.says);
  if (Math.abs(o.walk - now) < 0.05) label(g, o.second === "two" && now ? "x" : called, X, Yy - px * 1.5, px * 1.1, GOLD, 600);
  const at = (q) => (q[1] > y0 - px * 2 && q[1] < y1 && q[0] > b.x && q[0] < b.x + b.w ? Math.floor((q[0] - b.x) / w) : -1);
  o.over = (q) => at(q) >= 0 && at(q) < steps.length;
  o.grip = (q) => {
    if (!o.over(q)) return null;
    o.step = at(q);
    return true;
  };
  say(pen, "Press a step", b.x + w / 2, top(0) - px * 3.8);
};

// ── 1960 ─────────────────────────────────────────────────────────────────────────────────────
/** A smooth way through points with given slopes. */
const smooth = (g, points, slopes, colour, width) => {
  g.beginPath();
  points.forEach(([x, y], i) => {
    if (!i) return g.moveTo(x, y);
    const [u, v] = points[i - 1];
    const d = (x - u) / 3;
    return g.bezierCurveTo(u + d, v + slopes[i - 1] * d, x - d, y - slopes[i] * d, x, y);
  });
  g.strokeStyle = colour;
  g.lineWidth = width;
  g.lineCap = "round";
  g.stroke();
};
const surface = (pen) => {
  const { g, o, b, px, narrow } = pen;
  const ps = PRIMES.slice(0, narrow ? 8 : 12);
  const pad = px * 1.6;
  const X = (i) => b.x + pad + ((b.w - 2 * pad) * i) / (ps.length - 1);
  const [y0, h] = [b.y + px, b.h - px * 9.4];
  const Y = (t) => y0 + h * (1 - t);
  const step = X(1) - X(0);
  ps.forEach((p, i) => {
    line(g, [[X(i), Y(0) + 8], [X(i), Y(1) - 4]], DIM, 1.5);
    for (let t = 0; t < p; t++) dot(g, X(i), Y(t / p), clamp(h / p / 7, 1.6, 4), SOFT);
    label(g, p, X(i), Y(0) + px * 2, px, p % 4 === 3 ? SOFT : INK, 600);
  });
  // The gold curve: two branches that meet over 2 and over the primes that leave 3.
  const high = ps.map((p) => (p % 4 === 1 ? Math.max(...roots(p)) / p : 0.5));
  const slope = high.map((v, i) => (v === 0.5 ? 0 : (-h * ((high[i + 1] ?? v) - (high[i - 1] ?? v))) / (2 * step)));
  for (const s of [1, -1]) smooth(g, high.map((v, i) => [X(i), Y(0.5 + s * (v - 0.5))]), slope.map((v) => v * s), GOLD, 4);
  const squares = [];
  ps.forEach((p, i) => {
    if (p % 4 === 3) {
      dot(g, X(i), Y(0.5), px * 0.62, GOLD);
      squares.push([p * p, X(i), Y(0.5) - px * 1.2]);
    } else if (p === 2) dot(g, X(i), Y(0.5), px * 0.45, GOLD);
    else for (const s of [1, -1]) dot(g, X(i), Y(0.5 + s * (high[i] - 0.5)), px * 0.4, GOLD);
  });
  // The blue line. Where p divides twice, it takes the direction of the curve.
  const n = o.n;
  const v = n * n + 1;
  const f = factors(v);
  const often = (p) => f.filter((q) => q === p).length;
  const way = ps.map((p, i) => [X(i), Y((n % p) / p)]);
  const tilt = ps.map((p, i) => {
    const plain = ((way[i + 1] ?? way[i])[1] - (way[i - 1] ?? way[i])[1]) / (2 * step);
    if (!often(p) || p === 2) return plain;
    const gold = slope[i] * ((n % p) / p > 0.5 ? 1 : -1);
    // One crossing must be seen as one.
    return often(p) > 1 ? gold : Math.abs(plain - gold) < 0.5 ? gold + (plain < gold ? -0.8 : 0.8) : plain;
  });
  smooth(g, way, tilt, SKY, 3.5);
  ps.forEach((p, i) => often(p) && ringed(g, ...way[i], px * (0.6 + 0.28 * often(p)), INK, 2.5));
  for (const [t, u, v] of squares) {
    g.font = `600 ${px * 0.78}px ${FACE}`;
    g.lineWidth = 5;
    g.strokeStyle = BACK;
    g.textAlign = "center";
    g.strokeText(t, u, v);
    label(g, t, u, v, px * 0.78, GOLD, 600);
  }
  // The slider.
  const [sx, sw, sy] = [b.x + px * 4, b.w - px * 6, b.y + b.h - px * 0.4];
  line(g, [[sx, sy], [sx + sw, sy]], DIM, 4);
  dot(g, sx + (sw * n) / 60, sy, px * 0.62, SKY);
  label(g, "x = n", b.x, sy + px * 0.35, px, SKY, 600, "left");
  const y = Y(0) + px * 4.6;
  label(g, `n = ${n},   n² + 1 = ${[...new Set(f)].map((p) => `${p}${["", "", "²", "³"][often(p)] ?? ""}`).join(" · ") || 1}`, b.x + b.w / 2, y, px * 1.4, SKY, 600, "center", b.w);
  const most = Math.max(0, ...[...new Set(f)].filter((p) => p > 2).map(often));
  const beyond = [...new Set(f)].filter((p) => p > ps.at(-1));
  label(g, beyond.length ? `It also meets the curve over ${beyond.join(" and ")}, further on` : most > 1 ? "Where a prime divides more than once, they touch" : "They meet where a prime divides n² + 1", b.x + b.w / 2, y + px * 1.5, px * 0.95, INK, 400, "center", b.w);
  const go = (z) => (o.n = clamp(Math.round(((z[0] - sx) / sw) * 60), 0, 60));
  o.over = (q) => Math.abs(q[1] - sy) < 26 && q[0] > sx - 24;
  o.grip = (q) => {
    if (o.over(q)) {
      go(q);
      return go;
    }
    // Or take the line itself: it goes up and down with the hand over the last prime.
    const i = way.findIndex((w) => dist(q, w) < 26);
    if (i < 0) return null;
    const p = ps[i];
    const base = n - (n % p);
    return (z) => (o.n = clamp(base + clamp(Math.round((1 - (z[1] - y0) / h) * p), 0, p - 1), 0, 60));
  };
  say(pen, "Pull the blue line", b.x + b.w / 2, b.y - px * 0.1);
};

// ── 2024 ─────────────────────────────────────────────────────────────────────────────────────
const sheet = (g, x, y, s, colour) => {
  const u = s / 16;
  box(g, x - 2, y - 2, s + 4, s + 4, DARK);
  for (let i = 0; i < N; i++) box(g, x + (i % 16) * u + 0.5, y + Math.floor(i / 16) * u + 0.5, u - 1, u - 1, colour(i));
};
const HAZE = upto(33).map((i) => `hsl(${176 + i * 0.8} 34% ${22 + i * 1.75}%)`);
const letter = (pen) => {
  const { g, o, b, px, narrow } = pen;
  o.part = past(o, "split") > 0 ? "b" : null;
  if (o.part) return splitting(pen);
  const s = narrow ? Math.min((b.w - 16) / 2, (b.h - px * 5.6) / 2) : Math.min((b.w - px * 2) / 2, (b.h - px * 7.4) / 2);
  const cx = b.x + b.w / 2;
  const [xa, xb] = [cx - s - px * 0.6, cx + px * 0.6];
  const [ya, yb] = [b.y + px * 1.5, b.y + s + px * 5];
  const cap = (t, x, y, colour = INK) => label(g, t, x + s / 2, y - px * 0.5, px * 0.95, colour, 600, "center", s);
  cap("The letter m", xa, ya);
  sheet(g, xa, ya, s, (i) => (o.sheet[i] ? INK : DIM));
  const fog = (f) => (i) => (f ? HAZE[Math.floor((f[i] / Q) * 33)] : DIM);
  cap("On the way: d", xb, ya, SOFT);
  sheet(g, xb, ya, s, fog(o.mail?.d));
  cap("Everybody knows: b", xa, yb, SOFT);
  sheet(g, xa, yb, s, fog(o.key.b));
  const right = o.mail ? upto(N).filter((i) => o.read[i] === o.sheet[i]).length : 0;
  cap(!o.mail ? "Nothing has been sent" : o.wrongly ? "With a wrong key" : "What the receiver reads", xb, yb);
  sheet(g, xb, yb, s, (i) => (o.mail && o.read[i] ? (o.wrongly ? PULL : INK) : DIM));
  label(g, o.mail ? `${right} of 256 places are right` : "Draw, and send it", cx, yb + s + px * 1.7, px * 1.15, INK, 600);
  const at = (q) => {
    const [c, r] = [Math.floor((q[0] - xa) / (s / 16)), Math.floor((q[1] - ya) / (s / 16))];
    return c >= 0 && r >= 0 && c < 16 && r < 16 ? 16 * r + c : -1;
  };
  o.over = (q) => at(q) >= 0;
  o.grip = (q) => {
    const i = at(q);
    if (i < 0) return null;
    const v = 1 - o.sheet[i];
    const go = (z) => {
      if (at(z) < 0) return;
      o.sheet[at(z)] = v;
      o.mail = null;
    };
    go(q);
    return go;
  };
  return say(pen, "Draw here", xa + s / 2, yb - px * 2.1);
};
const splitting = (pen) => {
  const { g, o, b, px } = pen;
  const rows = 8;
  const s = (b.h - px * 5) / rows;
  for (let k = 0; k <= o.level; k++) {
    const row = split(k);
    const w = b.w / row.length;
    const e = 256 / row.length;
    row.forEach((_, i) => {
      box(g, b.x + i * w + (w > 6 ? 1.5 : 0.4), b.y + k * s, w - (w > 6 ? 3 : 0.8), s * 0.74, k === 1 ? GOLD : k ? (i % 2 ? "#3C8A8C" : "#54A3A2") : DIM);
      // The factors come in pairs, − r and + r.
      if (w > 58) rich(g, `x^{${e}} ${i % 2 || !k ? "+" : "−"} ${k ? row[i - (i % 2)] : 1}`, b.x + (i + 0.5) * w, b.y + k * s + s * 0.48, Math.min(px * 1.25, s * 0.4), k === 1 ? DARK : INK, 600, "center", w - 10);
    });
  }
  const y = b.y + b.h - px * 2.2;
  const n = 2 ** o.level;
  rich(g, n === 1 ? "One polynomial of degree 256" : `${n} factors of degree ${256 / n}`, b.x + b.w / 2, y, px * 1.35, INK, 600, "center", b.w);
  label(g, o.level < 7 ? "1729² + 1 = 898 · 3329" : "x² − c, and none of these c has a root", b.x + b.w / 2, y + px * 1.6, px, GOLD, 400, "center", b.w);
  o.over = (q) => q[0] > b.x && q[0] < b.x + b.w && q[1] > b.y && q[1] < b.y + rows * s;
  o.grip = (q) => {
    if (!o.over(q)) return null;
    o.level = clamp(Math.floor((q[1] - b.y) / s), 0, 7);
    return true;
  };
  say(pen, "Press further down", b.x + b.w / 2, b.y + b.h - px * 4.1);
};

// ── All of them ──────────────────────────────────────────────────────────────────────────────
const WALL = [
  ["The line", "no root", "The ring G has no map to the line"],
  ["The plane", "2", "x goes to i, or to −i"],
  ["65 hours", "4", "x goes to 8, 18, 47 or 57"],
    ["Hamilton", "a sphere", "x goes to any point on the surface of the ball"],
  ["G", "x and −x", "The ring in which nothing more is demanded"],
  ["Tables on 3 hours", "6", "x goes to one of these six tables"],
  ["5-adic integers", "2", "x goes to …431212, or to …013233"],
  ["Nine elements", "2", "a + bx with a, b from 3 hours: x goes to x, or to 2x"],
  ["3329 hours", "2", "x goes to 1729, or to 1600"],
];
/** The tables with two rows on the clock with three hours whose square is minus one. */
export const SIX = upto(81).map((v) => [Math.floor(v / 27), Math.floor(v / 9) % 3, Math.floor(v / 3) % 3, v % 3]).filter(([a, b, c, d]) => (a * a + b * c) % 3 === 2 && (d * d + b * c) % 3 === 2 && (b * (a + d)) % 3 === 0 && (c * (a + d)) % 3 === 0);
const wall = (pen) => {
  const { g, o, b, px, ms, narrow } = pen;
  const foot = px * 3;
  const gap = narrow ? 6 : 10;
  const [w, h] = [(b.w - 2 * gap) / 3, (b.h + (narrow ? 0 : 40) - foot - 2 * gap) / 3];
  const y0 = b.y - (narrow ? 0 : 40);
  const chosen = o.cell ?? 4;
  WALL.forEach(([title, n], i) => {
    const x = b.x + (i % 3) * (w + gap);
    const y = y0 + Math.floor(i / 3) * (h + gap);
    const on = i === chosen;
    box(g, x, y, w, h, i === 4 ? "#17646B" : "#0F545B");
    if (on) {
      g.strokeStyle = PULL;
      g.lineWidth = 3;
      g.strokeRect(x + 1.5, y + 1.5, w - 3, h - 3);
    }
    label(g, title, x + 8, y + px * 1.15, px * 0.82, INK, 600, "left", w * 0.95 - 8);
    label(g, n, x + w - 8, y + h - 9, px * 0.88, n === "no root" ? SOFT : GOLD, 600, "right");
    const [cx, cy] = [x + w / 2, y + h / 2 + px * 0.25];
    const R = Math.min(w, h) * (narrow ? 0.25 : 0.3);
    g.save();
    g.beginPath();
    g.rect(x + 3, y + px * 1.4, w - 6, h - px * 2.7);
    g.clip();
    if (i === 0) line(g, [[x + 12, cy], [x + w - 12, cy]], INK, 2);
    if (i === 1) {
      line(g, [[cx - R * 1.3, cy], [cx + R * 1.3, cy]], SOFT, 1.5);
      line(g, [[cx, cy - R], [cx, cy + R]], SOFT, 1.5);
      for (const s of [-0.72, 0.72]) dot(g, cx, cy + s * R, 6, GOLD);
    }
    if (i === 2) for (let t = 0; t < 65; t++) {
      const on2 = [8, 18, 47, 57].includes(t);
      dot(g, cx + R * Math.sin((TAU * t) / 65), cy - R * Math.cos((TAU * t) / 65), on2 ? 5.5 : 1.6, on2 ? GOLD : SOFT);
    }
    if (i === 3) for (let t = 0; t < 130; t++) {
      const z = 1 - (2 * t + 1) / 130;
      const a = t * 2.39996 + (still ? 0 : ms / 9000);
      const r = Math.sqrt(1 - z * z);
      faded(g, Math.sin(a) > 0 ? 1 : 0.35, () => dot(g, cx + R * r * Math.cos(a), cy - R * z, 2, GOLD));
    }
    if (i === 4) {
      const u = Math.max(13, R / 2.4);
      for (let a = -6; a <= 6; a++) for (let c = -4; c <= 4; c++) {
        const root = a === 0 && Math.abs(c) === 1;
        dot(g, cx + a * u, cy - c * u, root ? 5.5 : a || c ? 2 : 3.2, root ? GOLD : a || c ? SOFT : INK);
      }
    }
    if (i === 5) SIX.forEach((t, k) => {
      const [X, Y] = [cx + ((k % 3) - 1) * w * 0.28, cy + (k < 3 ? -1 : 1) * h * 0.15];
      const u = Math.min(h * 0.078, w * 0.058);
      t.forEach((v, j) => label(g, v, X + (j % 2 ? u : -u) * 0.62, Y + (j < 2 ? -0.1 : 1) * u * 1.3, u * 1.45, GOLD, 600));
      for (const s of [-1, 1]) line(g, [[X + s * u * 1.2, Y - u * 1.35], [X + s * u * 1.5, Y - u * 1.35], [X + s * u * 1.5, Y + u * 1.5], [X + s * u * 1.2, Y + u * 1.5]], SOFT, 1.2);
    });
    if (i === 6) ["… 4 3 1 2 1 2", "… 0 1 3 2 3 3"].forEach((t, k) => label(g, t, cx, cy + (k ? px * 1.3 : -px * 0.2), px * 1.05, GOLD, 600, "center", w - 16));
    if (i === 7) for (let a = 0; a < 3; a++) for (let c = 0; c < 3; c++) {
      const root = !a && c;
      dot(g, cx + (a - 1) * R * 0.75, cy - (c - 1) * R * 0.75, root ? 6.5 : 4, root ? GOLD : SOFT);
    }
    if (i === 8) label(g, "±1729", cx, cy + px * 0.5, Math.min(px * 1.9, w * 0.3), GOLD, 600);
    g.restore();
  });
  label(g, WALL[chosen][2], b.x + b.w / 2, y0 + 3 * h + 2 * gap + px * 1.9, px * 1.05, INK, 400, "center", b.w);
  const at = (q) => {
    const [c, r] = [Math.floor((q[0] - b.x) / (w + gap)), Math.floor((q[1] - y0) / (h + gap))];
    return c >= 0 && c < 3 && r >= 0 && r < 3 ? 3 * r + c : -1;
  };
  o.over = (q) => at(q) >= 0;
  o.grip = (q) => {
    if (at(q) < 0) return null;
    o.cell = at(q);
    return true;
  };
};
