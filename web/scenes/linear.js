// The subject of linear algebra: one table of nine numbers from the Nine Chapters, and how it has been read since.
// The table is the same in all pictures; only the box, at `flat`, has another number in its last place. The reader sets the three numbers it is given, and every picture is computed from both.
import { clamp, ease, hint, mix, past, seg, still, used } from "./engine.js";

const BACK = "#43281A";
const INK = "#F8EBD6";
const RED = "#FF8A5C";
const WOOD = "#5A3A28";
/** The good, the middling and the poor sort, and the axes that belong to them. */
const SORT = ["#F5C451", "#A7D07F", "#9CC9E6"];
const FACE = "Ysabeau, sans-serif";
const TAU = 2 * Math.PI;

// ── The table ────────────────────────────────────────────────────────────────────────────────
const M = [[3, 2, 1], [2, 3, 1], [1, 2, 3]];
const HARVEST = [39, 34, 26];
const ANSWER = [9.25, 4.25, 2.75];
/** The three directions it keeps, for 6, 2 and 1. */
const OWN = [[1, 1, 1], [1, 1, -3], [2, -3, 2]];
const LAMBDA = [6, 2, 1];
const LOW = -6;
const HIGH = 12;

const apply = (A, v) => A.map((r) => r[0] * v[0] + r[1] * v[1] + r[2] * v[2]);
const times = (A, B) => A.map((r) => [0, 1, 2].map((j) => r[0] * B[0][j] + r[1] * B[1][j] + r[2] * B[2][j]));
const turned = (A) => [0, 1, 2].map((i) => A.map((r) => r[i]));
const add = (a, b, k = 1) => a.map((x, i) => x + k * b[i]);
const scale = (a, k) => a.map((x) => x * k);
const inner = (a, b) => a[0] * b[0] + a[1] * b[1] + a[2] * b[2];
const cross = (a, b) => [a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0]];
const size = (a) => Math.hypot(...a);
const unit = (a) => scale(a, 1 / (size(a) || 1));
const volume = (A) => inner(A[0], cross(A[1], A[2]));
const undone = (A) => {
  const d = volume(A);
  return turned([cross(A[1], A[2]), cross(A[2], A[0]), cross(A[0], A[1])]).map((r) => scale(r, 1 / d));
};
const M2 = times(M, M);
const M3 = times(M, M2);
/** The coordinates of an arrow along the three kept directions. */
const PARTS = undone(turned(OWN));

/** Axes one can choose instead: each a list of three arrows whose box has the volume 1 or −1, so that the table stays whole. */
const AXES = [
  [[1, 0, 0], [0, 1, 0], [0, 0, 1]],
  [[1, 0, 0], [1, 1, 0], [0, 1, 1]],
  [[1, 1, 0], [0, 1, 0], [-1, 0, 1]],
  [[1, 0, 1], [0, 1, 0], [0, -1, 1]],
  [[0, 1, 0], [1, 1, 1], [0, 1, 1]],
];
/** The same map on other axes. */
const seen = (axes) => {
  const P = turned(axes);
  return times(undone(P), times(M, P)).map((r) => r.map((x) => Math.round(x)));
};

// ── The steps on the board: the columns are the three harvests ───────────────────────────────
const start = M.map((r, i) => [...r, HARVEST[i]]);
const STEPS = (() => {
  const out = [{ c: start, says: "" }];
  const push = (k, f, says, from) => {
    const c = out[out.length - 1].c.map((x) => [...x]);
    c[k] = c[k].map(f(c));
    out.push({ c, says, k, from });
  };
  push(1, () => (x) => 3 * x, "middle column × 3");
  for (let n = 0; n < 2; n++) push(1, (c) => (x, i) => x - c[0][i], "take away the right column", 0);
  push(2, () => (x) => 3 * x, "left column × 3");
  push(2, (c) => (x, i) => x - c[0][i], "take away the right column", 0);
  push(2, () => (x) => 5 * x, "left column × 5");
  for (let n = 0; n < 4; n++) push(2, (c) => (x, i) => x - c[1][i], "take away the middle column", 1);
  return out;
})();

/** The six ways to take one number from each row and column, with the sign of each. */
const SIX = [[0, 1, 2], [1, 2, 0], [2, 0, 1], [1, 0, 2], [0, 2, 1], [2, 1, 0]].map((w, i) => ({ w, sign: i < 3 ? 1 : -1, n: w.reduce((n, j, r) => n * M[r][j], 1) }));

// ── Writing ──────────────────────────────────────────────────────────────────────────────────
const FRACTION = { 25: "¼", 50: "½", 75: "¾" };
/** A number in quarters as one would write it by hand. */
const say = (x) => {
  const q = Math.round(x * 4) / 4;
  const a = Math.abs(q);
  const f = FRACTION[Math.round((a % 1) * 100)] ?? "";
  return `${q < 0 ? "−" : ""}${Math.floor(a) || !f ? Math.floor(a) : ""}${f}`;
};
const whole = (x) => String(Math.round(x)).replace("-", "−");
const label = (g, text, x, y, px, colour = INK, weight = 400, align = "center", room = Infinity) => {
  g.font = `${weight} ${px}px ${FACE}`;
  const wide = g.measureText(text).width;
  if (wide > room) g.font = `${weight} ${(px * room) / wide}px ${FACE}`;
  g.textAlign = align;
  g.textBaseline = "alphabetic";
  g.fillStyle = colour;
  g.fillText(text, x, y);
};
const line = (g, points, colour, width, close = false) => {
  g.beginPath();
  points.forEach((q, i) => (i ? g.lineTo(q[0], q[1]) : g.moveTo(q[0], q[1])));
  if (close) g.closePath();
  g.strokeStyle = colour;
  g.lineWidth = width;
  g.lineJoin = g.lineCap = "round";
  g.stroke();
};
const dot = (g, x, y, r, colour) => {
  g.beginPath();
  g.arc(x, y, r, 0, TAU);
  g.fillStyle = colour;
  g.fill();
};
const arrow = (g, a, b, colour, width) => {
  const l = Math.hypot(b[0] - a[0], b[1] - a[1]);
  if (l < 1) return dot(g, b[0], b[1], width, colour);
  const [u, v] = [(b[0] - a[0]) / l, (b[1] - a[1]) / l];
  const s = Math.min(l * 0.6, 4 + width * 2.6);
  line(g, [a, [b[0] - u * s * 0.6, b[1] - v * s * 0.6]], colour, width);
  g.beginPath();
  g.moveTo(b[0], b[1]);
  g.lineTo(b[0] - u * s - v * s * 0.45, b[1] - v * s + u * s * 0.45);
  g.lineTo(b[0] - u * s + v * s * 0.45, b[1] - v * s - u * s * 0.45);
  g.closePath();
  g.fillStyle = colour;
  return g.fill();
};
const faded = (g, alpha, f) => {
  if (alpha <= 0.01) return;
  g.save();
  g.globalAlpha *= Math.min(1, alpha);
  f();
  g.restore();
};

/** Looking from a point: right, up and towards the eye, as the rows of a matrix. */
const looking = (from, up) => {
  const n = unit(from);
  const r = unit(cross(up, n));
  return [r, cross(n, r), n];
};
const swing = (yaw, pitch) => {
  const [c, s, d, e] = [Math.cos(yaw), Math.sin(yaw), Math.cos(pitch), Math.sin(pitch)];
  return times([[1, 0, 0], [0, d, -e], [0, e, d]], [[c, 0, s], [0, 1, 0], [-s, 0, c]]);
};
/** From here all three kept directions can be seen at once. */
const BALL = looking([1.55, -1.1, 3.2], [0, 1, 0]);
/** And from here the three edges of the box are well apart. */
const CORNER = [1, -1.3, 0.55];
/** Along the plane into which the box falls at s = 3/5, so that one sees that it is flat. */
const EDGE = [0.79, -0.45, -0.51];
const ROOM = looking([1.2, -0.5, 1], [0, 1, 0]);

/** The lines along which directions are drawn: each arrow on them is a sum of parts that grow like the powers of 6, 2 and 1. */
const FLOW = (() => {
  const e = OWN.map(unit);
  const out = [];
  for (const s of [1, -1])
    for (const m of [1, -1])
      for (const k of [0.03, 0.3, 2, -0.03, -0.3, -2])
        out.push([...Array(61).keys()].map((i) => {
          const t = (i - 30) / 7;
          return unit(add(add(scale(e[0], k * 6 ** t), e[1], m * 2 ** t), e[2], s));
        }));
  return out;
})();

const CROWD = 200;

export default {
  setup() {
    const o = this;
    Object.assign(o, { u: [4, 4, 4], v: [4, 4, 4], yaw: 0, pitch: 0, step: 0, seen: 0, base: 0, axes: AXES[0], from: AXES[0], t0: -1e9, own: false, bars: [], places: [], solved: false });
    // One seeded stream, so that a walk looks like chance and still can be repeated.
    let seed = 20261226;
    o.chance = () => {
      seed = (seed + 0x6d2b79f5) | 0;
      let t = Math.imul(seed ^ (seed >>> 15), 1 | seed);
      t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
      return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
    };
    o.begin();

    o.set = (v) => {
      o.u = v.map((x) => clamp(Math.round(x * 4) / 4, LOW, HIGH));
      used.linear = true;
      o.begin();
    };
    const GIVEN = { ones: [1, 1, 1], two: [1, 1, -3], third: [2, -3, 2], answer: ANSWER };
    o.el.addEventListener("click", (e) => {
      const key = e.target.closest?.("[data-do]")?.dataset.do;
      if (GIVEN[key]) o.set(GIVEN[key]);
      if (key === "axes") {
        o.base = (o.base % (AXES.length - 1)) + 1;
        o.choose(AXES[o.base]);
      }
    });

    const at = (e) => {
      const b = o.cv.getBoundingClientRect();
      return [e.clientX - b.left, e.clientY - b.top];
    };
    const bar = (q) => o.bars.findIndex((b) => q[0] > b.x - 8 && q[0] < b.x + b.w + 8 && q[1] > b.y && q[1] < b.y + b.h + 10);
    const pull = (k, q) => {
      const b = o.bars[k];
      const v = [...o.u];
      v[k] = mix(LOW, HIGH, clamp((q[0] - b.x) / b.w));
      o.set(v);
    };
    const place = (q) => (Math.round(o.p) === 6 ? o.places.findIndex((c) => Math.hypot(q[0] - c[0], q[1] - c[1]) < c[2]) : -1);
    const solid = () => [2, 3, 5, 7].includes(Math.round(o.p));
    o.cv.addEventListener("pointerdown", (e) => {
      const q = at(e);
      const k = bar(q);
      const c = place(q);
      if (c >= 0) return o.begin([0, 1, 2].map((i) => Number(i === c)));
      if (k < 0 && !solid()) return undefined;
      o.held = { k, q };
      if (k >= 0) pull(k, q);
      o.cv.setPointerCapture(e.pointerId);
      return e.preventDefault();
    });
    o.cv.addEventListener("pointermove", (e) => {
      const q = at(e);
      if (!o.held) {
        o.cv.style.cursor = bar(q) >= 0 ? "ew-resize" : place(q) >= 0 ? "pointer" : solid() ? "grab" : "";
        return;
      }
      if (o.held.k >= 0) return pull(o.held.k, q);
      o.yaw += (q[0] - o.held.q[0]) * 0.009;
      o.pitch = clamp(o.pitch + (q[1] - o.held.q[1]) * 0.009, -1.4, 1.4);
      o.held.q = q;
    });
    const end = () => (o.held = null);
    o.cv.addEventListener("pointerup", end);
    o.cv.addEventListener("pointercancel", end);
    o.cv.addEventListener("touchstart", (e) => o.held && e.preventDefault(), { passive: false });
  },

  /** Other axes, to which the old ones move. */
  choose(axes) {
    if (axes === this.axes) return;
    Object.assign(this, { from: this.axes, axes, t0: performance.now() });
  },

  /** The walkers begin, in the proportion of the three numbers or all at one place. */
  begin(share = this.u.map((x) => Math.max(0, x))) {
    const sum = share[0] + share[1] + share[2];
    const s = sum ? scale(share, 1 / sum) : [1 / 3, 1 / 3, 1 / 3];
    this.walk = [...Array(CROWD).keys()].map((i) => {
      const x = (i + 0.5) / CROWD;
      const at = x < s[0] ? 0 : x < s[0] + s[1] ? 1 : 2;
      return { at, was: at, a: TAU * ((i * 0.754878) % 1), d: Math.sqrt(((i * 0.56984) % 1) * 0.94 + 0.02) };
    });
    Object.assign(this, { walked: 0, next: performance.now() + 1500 });
  },

  draw(p) {
    const o = this;
    const g = o.cv.getContext("2d");
    const ms = performance.now();
    const dt = Math.min(0.1, (ms - (o.ms ?? ms)) / 1000);
    o.ms = ms;
    o.v = o.v.map((x, i) => (still || Math.abs(x - o.u[i]) < 0.004 ? o.u[i] : mix(x, o.u[i], 1 - Math.exp(-dt * 11))));

    // The board plays the steps of the sentence that is being read, one after the other.
    const goal = p < 0.9 ? 0 : p > 1.9 || past(o, "last") > 0 ? 10 : past(o, "second") > 0 ? 5 : past(o, "first") > 0 ? 3 : 0;
    const pace = dt / (Math.abs(goal - o.step) > 5 ? 0.35 : 0.75);
    o.step = still || p > 2.2 ? goal : o.step < goal ? Math.min(goal, o.step + pace) : Math.max(goal, o.step - 3 * pace);
    if (o.step >= 10 && !o.solved) {
      o.solved = true;
      o.set(ANSWER);
      used.linear = false;
    }

    const own = p > 4.5 && past(o, "own") > 0;
    if (own !== o.own) {
      o.own = own;
      o.choose(own ? OWN : AXES[o.base]);
    }
    if (ms > o.next && p > 5.3 && p < 7.6) {
      o.next = ms + 1150;
      o.walked++;
      for (const a of o.walk) {
        a.was = a.at;
        const x = o.chance() * 6;
        a.at = x < M[a.was][0] ? 0 : x < M[a.was][0] + M[a.was][1] ? 1 : 2;
      }
    }

    g.setTransform(o.d, 0, 0, o.d, 0, 0);
    g.fillStyle = BACK;
    g.fillRect(0, 0, o.w, o.h);
    const bar = o.narrow ? 50 : 58;
    const { x, y, w, h } = o.r;
    const top = o.narrow ? 0 : 50;
    const box = { x, y: y + top, w, h: h - bar - top - 26 };
    const on = (a) => clamp(1 - 2.2 * Math.abs(a - p));
    const pen = { g, o, p, ms, narrow: o.narrow };
    if (!o.narrow) faded(g, Math.min(seg(p, 0.5, 1), 1 - seg(p, 6.1, 6.6)), () => timeline(pen, x, y, w));
    faded(g, Math.max(1 - 2.2 * p, seg(p, 8.3, 8.9)), () => field(pen, box));
    faded(g, on(1), () => board(pen, box));
    faded(g, on(2), () => boxes(pen, box));
    faded(g, on(3), () => ball(pen, box));
    faded(g, on(4), () => letter(pen, box));
    faded(g, on(5), () => axes(pen, box));
    faded(g, on(6), () => chances(pen, box));
    faded(g, on(7), () => wall(pen, box));
    faded(g, on(8), () => around(pen, box));
    given(pen, x, y + h - bar, w, bar);
    if (p < 0.4) hint(g, "linear", "Pull at the three numbers", x + w / 2, y + h - bar - 10, 1 - p * 2.5, INK, `600 ${o.narrow ? 14 : 16}px ${FACE}`);
  },
};

// ── The three numbers one gives ──────────────────────────────────────────────────────────────
const NAMES = ["good", "middling", "poor"];
const given = ({ g, o }, x, y, w, h) => {
  const gap = o.narrow ? 16 : 30;
  const u = (w - 2 * gap) / 3;
  o.bars = [0, 1, 2].map((k) => ({ x: x + k * (u + gap), y, w: u, h }));
  o.bars.forEach((b, k) => {
    const at = (v) => b.x + (b.w * (v - LOW)) / (HIGH - LOW);
    const base = b.y + h - 13;
    label(g, `${"xyz"[k]} = ${say(o.u[k])}`, b.x, b.y + 20, o.narrow ? 17 : 21, SORT[k], 600, "left");
    if (!o.narrow) label(g, NAMES[k], b.x + b.w, b.y + 20, 16, INK, 400, "right");
    line(g, [[b.x, base], [b.x + b.w, base]], "#8A6A52", 3);
    line(g, [[at(0), base - 6], [at(0), base + 6]], INK, 1.5);
    line(g, [[at(0), base], [at(o.v[k]), base]], SORT[k], 5);
    dot(g, at(o.v[k]), base, o.narrow ? 9 : 10, SORT[k]);
  });
};

// ── The years, drawn to scale ────────────────────────────────────────────────────────────────
const YEARS = [263, 1750, 1829, 1858, 1888, 1907, 1998];
const timeline = ({ g, o, p }, x, y, w) => {
  const at = (year) => x + 14 + ((w - 28) * (year - 263)) / (1998 - 263);
  line(g, [[at(263), y], [at(1998), y]], INK, 1.3);
  YEARS.forEach((year) => dot(g, at(year), y, 3, INK));
  // The last section has two years: 1998 comes with its own paragraph.
  const k = clamp(p - 1, 0, 5) + (p > 5.9 ? seg(past(o, "search"), -90, 70) : 0);
  const i = Math.floor(k);
  const now = mix(YEARS[i], YEARS[Math.min(6, i + 1)], ease(k - i));
  dot(g, at(now), y, 8, RED);
  label(g, String(Math.round(now)), clamp(at(now), x + 24, x + w - 24), y + 34, 23, RED, 600);
};

// ── The field: three lots of bundles, and what each lot gives ────────────────────────────────
const sheaf = (g, x, y, s, colour) => {
  g.strokeStyle = colour;
  g.lineWidth = Math.max(1, s * 0.055);
  g.lineCap = "round";
  for (let i = -3; i <= 3; i++) {
    const a = i / 3;
    g.beginPath();
    g.moveTo(x + a * s * 0.2, y + s * 0.5);
    g.quadraticCurveTo(x + a * s * 0.07, y + s * 0.12, x + a * s * 0.34, y - s * 0.38 + Math.abs(a) * s * 0.07);
    g.stroke();
    g.beginPath();
    g.ellipse(x + a * s * 0.37, y - s * 0.44 + Math.abs(a) * s * 0.09, s * 0.045, s * 0.1, a * 0.5, 0, TAU);
    g.fillStyle = colour;
    g.fill();
  }
  line(g, [[x - s * 0.13, y + s * 0.13], [x + s * 0.13, y + s * 0.13]], BACK, Math.max(2, s * 0.09));
};
const field = ({ g, o, narrow }, b, mini) => {
  const H = b.h / 3;
  // A lot gives from -36 to 72, so zero stands a third of the way.
  const zero = b.x + b.w * 0.34;
  const unitless = (b.w * 0.64) / 72;
  M.forEach((row, i) => {
    const y = b.y + i * H;
    const s = Math.min(H * 0.5, b.w / 8.1);
    let n = 0;
    row.forEach((count, k) => {
      for (let j = 0; j < count; j++) sheaf(g, b.x + s * (0.55 + n++ * 1.02 + k * 0.28), y + s * 0.62, s, SORT[k]);
    });
    // What the lot gives, laid end to end; what is below zero goes back again underneath.
    const base = y + s * 1.36 + (mini ? 0 : 5);
    const t = Math.min(mini ? 7 : narrow ? 13 : 20, H * 0.14);
    let at = 0;
    for (const sign of [1, -1])
      row.forEach((count, k) => {
        const part = count * o.v[k];
        if (part * sign <= 0) return;
        const [p, q] = [zero + at * unitless, zero + (at + part) * unitless];
        g.fillStyle = SORT[k];
        g.fillRect(Math.min(p, q), base + (sign < 0 ? t + 2 : 0), Math.abs(q - p), sign < 0 ? t * 0.4 : t);
        at += part;
      });
    const total = inner(row, o.v);
    const goal = zero + HARVEST[i] * unitless;
    const hit = Math.abs(inner(row, o.u) - HARVEST[i]) < 0.01;
    line(g, [[zero, base - 4], [zero, base + t + 4]], INK, 1.2);
    line(g, [[goal, base - 7], [goal, base + t + 7]], hit ? RED : INK, hit ? 5 : 2.5);
    if (mini) return;
    const f = narrow ? 14 : 18;
    if (H < 52) return label(g, `${say(total)} of ${HARVEST[i]}`, b.x + b.w, y + 14, f, hit ? RED : INK, 600, "right");
    label(g, say(total), b.x + b.w, y + s * 0.62, f + 7, hit ? RED : INK, 600, "right");
    label(g, `of ${HARVEST[i]}`, b.x + b.w, y + s * 0.62 + f + 4, f, hit ? RED : INK, 400, "right");
  });
};

// ── The board with its rods ──────────────────────────────────────────────────────────────────
/** A digit in rods: strokes up to five; from six on, one stroke across stands for five. Tens lie on their side. */
const rods = (g, digit, x, y, s, lying, colour) => {
  if (!digit) return;
  const many = digit > 5 ? digit - 5 : digit;
  g.save();
  g.translate(x, y);
  if (lying) g.rotate(Math.PI / 2);
  const gap = Math.min(s * 0.17, (s * 0.72) / Math.max(1, many - 1));
  const from = digit > 5 ? -s * 0.2 : -s * 0.38;
  for (let i = 0; i < many; i++) line(g, [[(i - (many - 1) / 2) * gap, from], [(i - (many - 1) / 2) * gap, s * 0.38]], colour, s * 0.075);
  if (digit > 5) line(g, [[-s * 0.36, -s * 0.32], [s * 0.36, -s * 0.32]], colour, s * 0.075);
  g.restore();
};
const number = (g, n, x, y, s, colour) => {
  const d = String(Math.round(n)).split("").map(Number);
  d.forEach((k, i) => rods(g, k, x + (i - (d.length - 1) / 2) * s * 0.86, y, s, (d.length - 1 - i) % 2 === 1, colour));
};
const board = ({ g, o, narrow }, b) => {
  const note = narrow ? 26 : 40;
  const side = narrow ? 0 : 74;
  const f = { x: b.x + side, y: b.y, w: b.w - side, h: b.h - note };
  const [C, R] = [f.w / 3, f.h / 4];
  g.fillStyle = WOOD;
  g.beginPath();
  g.roundRect(f.x, f.y, f.w, f.h, 6);
  g.fill();
  for (let i = 1; i < 3; i++) line(g, [[f.x + i * C, f.y], [f.x + i * C, f.y + f.h]], "#7A5A44", 1);
  line(g, [[f.x, f.y + 3 * R], [f.x + f.w, f.y + 3 * R]], INK, 1.5);
  if (side) [...NAMES, "measures"].forEach((t, i) => label(g, t, f.x - 10, f.y + (i + 0.5) * R + 6, 16, SORT[i] ?? INK, 400, "right", side - 10));
  const k = Math.min(9, Math.floor(o.step));
  const t = o.step >= 10 ? 1 : ease(clamp((o.step - k) * 1.5));
  const [before, after] = [STEPS[k], STEPS[k + 1]];
  const moving = o.step > k || o.step >= 10;
  const s = Math.min(C * 0.29, R * 0.62);
  for (let c = 0; c < 3; c++) {
    // The first harvest lies on the right.
    const cx = f.x + (2.5 - c) * C;
    if (moving && t < 1 && after.k === c) {
      g.fillStyle = "rgba(255,138,92,.16)";
      g.fillRect(cx - C / 2, f.y, C, f.h);
    }
    for (let r = 0; r < 4; r++) {
      const cy = f.y + (r + 0.46) * R;
      const [n, m] = [before.c[c][r], after.c[c][r]];
      const colour = r < 3 ? SORT[r] : INK;
      const put = (n, alpha) =>
        faded(g, alpha, () => {
          number(g, n, cx, cy, s, colour);
          label(g, String(n), cx + C * 0.46, f.y + (r + 1) * R - 7, narrow ? 13 : 16, INK, 400, "right");
        });
      if (n === m || !moving) put(n, 1);
      else {
        put(n, 1 - 2 * t);
        put(m, 2 * t - 1);
      }
      if (moving && after.k === c && after.from !== undefined && t < 1)
        faded(g, 0.75 * Math.sin(Math.PI * t), () => number(g, before.c[after.from][r], mix(f.x + (2.5 - after.from) * C, cx, t), cy, s, RED));
    }
  }
  const says = o.step >= 10 ? "36 bundles of the poor sort give 99 measures" : moving ? after.says : "";
  label(g, says, f.x + f.w / 2, b.y + b.h - (narrow ? 6 : 10), narrow ? 15 : 19, RED, 600, "center", f.w);
};

// ── The box ──────────────────────────────────────────────────────────────────────────────────
const box3 = (g, see, edges, origin, colours, alpha) => {
  const at = (i) => edges.reduce((s, e, k) => (i & (1 << k) ? add(s, e) : s), origin);
  const P = [...Array(8).keys()].map((i) => see(at(i)));
  const faces = [0, 1, 2].flatMap((k) => {
    const [a, b] = [1 << ((k + 1) % 3), 1 << ((k + 2) % 3)];
    return [0, 1 << k].map((c) => ({ q: [c, c + a, c + a + b, c + b], k }));
  });
  faces.sort((s, t) => s.q.reduce((z, i) => z + P[i][2], 0) - t.q.reduce((z, i) => z + P[i][2], 0));
  faces.forEach(({ q, k }) => {
    g.beginPath();
    q.forEach((i, n) => (n ? g.lineTo(P[i][0], P[i][1]) : g.moveTo(P[i][0], P[i][1])));
    g.closePath();
    faded(g, alpha, () => {
      g.fillStyle = colours[k];
      g.fill();
    });
    line(g, q.map((i) => P[i]), INK, 1, true);
  });
};
const boxes = (pen, b, mini) => {
  const { g, o, p, narrow, ms } = pen;
  const row = mini ? 0 : seg(past(o, "boxes"), -20, 200);
  const flat = mini ? 0 : p > 2.6 ? 1 : seg(past(o, "flat"), 0, 240);
  const many = row * (1 - seg(flat, 0, 0.3));
  const s = Math.round(100 * mix(3, 0.6, seg(flat, 0.3, 1))) / 100;
  const cols = turned([M[0], M[1], [1, 2, s]]);
  const look = looking(add(scale(CORNER, 1 - seg(flat, 0.35, 1)), EDGE, seg(flat, 0.35, 1)), [0, 0, 1]);
  const V = times(swing(o.yaw + (still ? 0 : 0.12 * Math.sin(ms / 2600)), o.pitch), look);
  const [x, y, z] = o.v;
  const t = apply(M, o.v);
  const foot = mini ? 0 : narrow ? 58 : 84;
  const c = [b.x + b.w / 2, b.y + (b.h - foot) / 2];
  const push = seg(many, 0.45, 1);
  // The first edge: a, then as many of it as were given, then pushed askew until it is the total.
  const long = add(scale(cols[0], x), add(scale(cols[1], y), cols[2], z), push);
  const first = many > 0 ? add(scale(cols[0], 1 - seg(many, 0, 0.45)), long, seg(many, 0, 0.45)) : cols[0];
  const edges = [first, cols[1], cols[2]];
  // Seen from as far as it needs.
  const mid = scale(add(add(edges[0], edges[1]), edges[2]), 0.5);
  const reach = [0, 1, 2, 3, 4, 5, 6, 7].map((i) => apply(V, add(edges.reduce((q, e, k) => (i & (1 << k) ? add(q, e) : q), [0, 0, 0]), mid, -1)));
  const z0 = Math.min((b.w * 0.44) / Math.max(1, ...reach.map((q) => Math.abs(q[0]))), ((b.h - foot) * 0.44) / Math.max(1, ...reach.map((q) => Math.abs(q[1]))));
  const see = (q) => {
    const r = apply(V, add(q, mid, -1));
    return [c[0] + r[0] * z0, c[1] - r[1] * z0, r[2]];
  };
  box3(g, see, edges, [0, 0, 0], SORT, 0.42);
  // The seams between the boxes in the row.
  if (many > 0.45 && Math.abs(x) >= 1)
    for (let k = 1; k < Math.abs(x); k++) {
      const q = scale(first, k / Math.abs(x));
      line(g, [q, add(q, cols[1]), add(add(q, cols[1]), cols[2]), add(q, cols[2])].map(see), INK, 1, true);
    }
  const O = see([0, 0, 0]);
  edges.forEach((e, k) => arrow(g, O, see(e), k || many < 0.3 ? SORT[k] : mixed(SORT[0], RED, push), mini ? 2 : 4));
  if (mini) return;
  edges.forEach((e, k) => {
    const q = see(scale(e, 1));
    const l = Math.hypot(q[0] - O[0], q[1] - O[1]) || 1;
    if (many < 0.3 || !k) label(g, k || !many ? "abc"[k] : push === 1 ? "t" : many >= 0.45 && push === 0 ? "x a" : "", clamp(q[0] + ((q[0] - O[0]) / l) * 18, b.x + 12, b.x + b.w - 12), clamp(q[1] + ((q[1] - O[1]) / l) * 18 + 6, b.y + 14, b.y + b.h - foot), narrow ? 17 : 22, k || many < 0.3 ? SORT[k] : RED, 600);
  });
  const px = narrow ? 17 : 24;
  const y0 = b.y + b.h - foot + (narrow ? 22 : 32);
  const mx = b.x + b.w / 2;
  const settled = o.v.every((n, i) => n === o.u[i]);
  if (many > 0 && (many < 1 || !settled)) {
    // Between two pictures only the volume of the box that is drawn can be said.
    label(g, `volume ${volume(edges).toFixed(2).replace("-", "−")}`, mx, y0 + px * 1.35, px, RED, 600, "center", b.w);
  } else if (flat > 0.02) {
    const d = 5 * s - 3;
    label(g, `s = ${s.toFixed(2)}`, mx, y0, px, INK, 400);
    label(g, d < 0.005 ? "volume 0" : `volume 5s − 3 = ${d.toFixed(2)}`, mx, y0 + px * 1.35, px, RED, 600, "center", b.w);
  } else if (many > 0) {
    label(g, `volume of the box with t for a: ${say(x)} · 12 = ${say(12 * x)}`, mx, y0, px, INK, 400, "center", b.w);
    label(g, `x = ${say(12 * x)} ∶ 12 = ${say(x)}`, mx, y0 + px * 1.35, px, RED, 600, "center", b.w);
  } else {
    // The six products, each with its way through the table.
    const u = b.w / 6;
    SIX.forEach(({ w, sign, n }, i) => {
      const e = Math.min(narrow ? 5 : 8, u * 0.11);
      const cx = b.x + (i + 0.5) * u;
      for (let r = 0; r < 3; r++) for (let q = 0; q < 3; q++) dot(g, cx + (q - 1) * e * 2.2, y0 - 12 + (r - 1) * e * 2.2, w[r] === q ? e * 0.95 : e * 0.28, w[r] === q ? (sign > 0 ? INK : RED) : "#A98A72");
      label(g, `${sign > 0 ? "+" : "−"} ${n}`, cx, y0 + (narrow ? 20 : 30), narrow ? 15 : 20, sign > 0 ? INK : RED, 600);
    });
  }
};
const mixed = (a, b, t) => {
  const f = (c) => [1, 3, 5].map((i) => parseInt(c.slice(i, i + 2), 16));
  const [p, q] = [f(a), f(b)];
  return `rgb(${p.map((x, i) => Math.round(mix(x, q[i], t))).join()})`;
};

// ── The directions, on a ball ────────────────────────────────────────────────────────────────
const ball = (pen, b, mini) => {
  const { g, o, p, narrow, ms } = pen;
  const V = times(swing(o.yaw + (still ? 0 : 0.08 * Math.sin(ms / 3000)), o.pitch), BALL);
  const foot = mini ? 0 : narrow ? 26 : 38;
  const R = Math.min(b.w, b.h - foot) * (mini ? 0.47 : 0.44);
  const [cx, cy] = [b.x + b.w / 2, b.y + (b.h - foot) / 2];
  const see = (q) => {
    const r = apply(V, q);
    return [cx + r[0] * R, cy - r[1] * R, r[2]];
  };
  dot(g, cx, cy, R, WOOD);
  const drawn = mini ? 0 : ((ms / 1000) * 3.5) % 6;
  FLOW.forEach((path) => {
    const q = path.map(see);
    for (let i = 1; i < q.length; i++) {
      const front = (q[i][2] + q[i - 1][2]) / 2 > 0;
      if (mini && !front) continue;
      // A brighter piece runs along each line, to show which way it goes.
      const run = !still && !mini && front && (i - drawn + 60) % 6 < 1.6;
      line(g, [q[i - 1], q[i]], run ? INK : front ? "#B08D72" : "#6B4A36", run ? 2 : front ? 1.2 : 0.8);
    }
  });
  const three = mini ? 1 : p > 3.5 ? 1 : seg(past(o, "three"), -40, 80);
  OWN.forEach((e, k) =>
    [1, -1].forEach((s) => {
      const q = see(scale(unit(e), s));
      if (q[2] < 0) return faded(g, 0.35 * three, () => dot(g, q[0], q[1], mini ? 2.5 : 5, RED));
      return faded(g, three, () => {
        const knob = Math.min(13, R * 0.12);
        dot(g, q[0], q[1], mini ? 4 : knob, RED);
        if (!mini) label(g, String(LAMBDA[k]), q[0], q[1] + knob * 0.46, knob * 1.4, BACK, 600);
      });
    }),
  );
  const f = narrow ? 14 : 18;
  if (size(o.v) < 0.05) {
    if (!mini) label(g, "zero has no direction", cx, b.y + b.h - 8, f, INK, 400, "center", b.w);
    return;
  }
  const again = !mini && (p > 3.5 || past(o, "again") > 0);
  const steps = [o.v];
  for (let k = 0; k < (again ? 7 : 1); k++) steps.push(scale(apply(M, steps[k]), 1 / size(steps[k])));
  const spots = steps.map((v) => see(unit(v)));
  const live = again && !still ? ((ms / 700) % 9) : 9;
  spots.forEach((q, k) => {
    if (k > live) return;
    if (k) {
      // The way from one direction to the next, along the ball.
      const arc = [...Array(13).keys()].map((i) => see(unit(add(scale(unit(steps[k - 1]), 1 - i / 12), unit(steps[k]), i / 12))));
      faded(g, q[2] > 0 ? 1 : 0.4, () => line(g, arc, INK, mini ? 1.4 : 2.6));
    }
  });
  spots.forEach((q, k) => k <= live && faded(g, q[2] > 0 ? 1 : 0.45, () => dot(g, q[0], q[1], (mini ? 3 : k ? 6 : 8), k ? INK : SORT[0])));
  if (mini) return;
  const kept = Math.hypot(...cross(unit(steps[0]), unit(steps[1]))) < 1e-3;
  if (!kept && !again) {
    label(g, "v", spots[0][0] - 14, spots[0][1] - 8, f + 3, SORT[0], 600);
    label(g, "Mv", spots[1][0] + 20, spots[1][1] - 10, f + 3, INK, 600);
  }
  const back = spots[0][2] < 0 ? " (v is on the far side: turn the ball)" : "";
  label(g, kept ? `Mv = ${whole(inner(steps[1], unit(steps[0])))} v: this direction is kept` : again ? "v, Mv, M²v, M³v and so on" : `Mv points another way than v${back}`, cx, b.y + b.h - 8, f, kept ? RED : INK, kept ? 600 : 400, "center", b.w);
};

// ── The letter: four tables that add up to nothing, and a walk that ends where it began ──────
const grid = (g, T, x, y, s, px, colour = () => INK, frame = "#A98A72") => {
  line(g, [[x + s * 0.12, y], [x, y], [x, y + 3 * s], [x + s * 0.12, y + 3 * s]], frame, 1.5);
  line(g, [[x + 2.88 * s, y], [x + 3 * s, y], [x + 3 * s, y + 3 * s], [x + 2.88 * s, y + 3 * s]], frame, 1.5);
  T.forEach((r, i) => r.forEach((n, j) => label(g, whole(n), x + (j + 0.5) * s, y + (i + 0.5) * s + px * 0.33, px, colour(i, j), 600)));
};
/** How far a point is from a piece of a line. */
const away = (q, a, b) => {
  const d = add(b, a, -1);
  const t = clamp(((q[0] - a[0]) * d[0] + (q[1] - a[1]) * d[1]) / (d[0] ** 2 + d[1] ** 2 || 1));
  return Math.hypot(q[0] - a[0] - t * d[0], q[1] - a[1] - t * d[1]);
};
const FOUR = [[1, M3, "M³"], [-9, M2, "M²"], [20, M, "M"], [-12, AXES[0], "1"]];
const walk = ({ g, o }, b, mini) => {
  const [a, c, d] = apply(PARTS, o.v);
  // Across: the part along (1, 1, 1). Upwards: the other two parts. So the picture is stretched, but straight stays straight.
  const legs = [1, -9, 20, -12].map((k, i) => {
    const e = 3 - i;
    return [k * 6 ** e * a, k * (2 ** e * c + 0.6 * d)];
  });
  const at = [[0, 0]];
  legs.forEach((l) => at.push(add(at[at.length - 1], l)));
  const [lo, hi] = [0, 1].map((k) => [Math.min(...at.map((q) => q[k])), Math.max(...at.map((q) => q[k]))]);
  const m = mini ? 6 : 34;
  const n = Math.min(m, b.h * 0.2);
  const X = (q) => (lo[1] - lo[0] < 1e-6 ? b.x + b.w / 2 : mix(b.x + m, b.x + b.w - m, (q[0] - lo[0]) / (lo[1] - lo[0])));
  const Y = (q) => (hi[1] - hi[0] < 1e-6 ? b.y + b.h / 2 : mix(b.y + b.h - n, b.y + n, (q[1] - hi[0]) / (hi[1] - hi[0])));
  const P = at.map((q) => [X(q), Y(q)]);
  P.slice(1).forEach((q, i) => arrow(g, P[i], q, [INK, RED, INK, RED][i], mini ? 1.8 : 3.4));
  dot(g, ...P[0], mini ? 3.5 : 8, SORT[0]);
  return P;
};
const letter = (pen, b) => {
  const { g, o, ms, narrow } = pen;
  const gap = narrow ? 18 : 34;
  const s = Math.min((b.w - 3 * gap - (narrow ? 24 : 40)) / 12, b.h * 0.12, 46);
  const px = Math.min(s * 0.52, 21);
  const x0 = b.x + (b.w - 12 * s - 3 * gap) / 2 + (narrow ? 4 : 8);
  const top = b.y + (narrow ? 20 : 34);
  const spot = still ? 0 : Math.floor(ms / 1600) % 9;
  const [r, c] = [Math.floor(spot / 3), spot % 3];
  FOUR.forEach(([k, T, name], i) => {
    const x = x0 + i * (3 * s + gap);
    grid(g, T, x, top, s, px, (a, d) => (a === r && d === c ? RED : INK));
    label(g, name, x + 1.5 * s, top - (narrow ? 6 : 11), narrow ? 15 : 20, INK, 600);
    if (i) label(g, `${k < 0 ? "−" : "+"}${Math.abs(k)}`, x - gap / 2 + 1, top + 1.5 * s + 5, narrow ? 12 : 18, INK, 400);
  });
  const sum = FOUR.map(([k, T], i) => `${i ? (k < 0 ? " − " : " + ") : ""}${i ? `${Math.abs(k)} · ` : ""}${T[r][c]}`).join("");
  label(g, `${sum} = 0`, b.x + b.w / 2, top + 3 * s + (narrow ? 24 : 38), narrow ? 15 : 20, RED, 600, "center", b.w);
  const y = top + 3 * s + (narrow ? 34 : 60);
  if (size(o.v) < 0.05) {
    label(g, "all four steps are zero", b.x + b.w / 2, y + 40, narrow ? 14 : 18, INK);
    return;
  }
  const P = walk(pen, { x: b.x, y, w: b.w, h: b.y + b.h - y }, false);
  const f = narrow ? 14 : 18;
  const mid = [0, 1].map((k) => (P[0][k] + P[1][k] + P[2][k] + P[3][k]) / 4);
  ["M³v", "− 9 M²v", "+ 20 Mv", "− 12 v"].forEach((t, i) => {
    const q = [0, 1].map((k) => (P[i][k] + P[i + 1][k]) / 2);
    // Beside its leg, as far away as the word is wide, and on the side where the other legs are farther off.
    const n = unit([P[i][1] - P[i + 1][1], P[i + 1][0] - P[i][0]]);
    g.font = `600 ${f}px ${FACE}`;
    const wide = g.measureText(t).width / 2;
    const spot = [1, -1]
      .map((side) => [clamp(q[0] + side * n[0] * (wide + 10), b.x + wide, b.x + b.w - wide), clamp(q[1] + side * n[1] * 17, y + 10, b.y + b.h - 8)])
      .map((c) => ({ c, far: Math.min(...P.slice(1).map((e, m) => away(c, P[m], e))) }))
      .sort((a, c) => c.far - a.far)[0];
    if (spot.far < f * 0.6) return;
    label(g, t, spot.c[0], spot.c[1] + 6, f, i % 2 ? RED : INK, 600);
  });
};

// ── The axes ─────────────────────────────────────────────────────────────────────────────────
const axes = (pen, b, mini) => {
  const { g, o, ms, narrow } = pen;
  const V = times(swing(o.yaw + (still ? 0 : 0.1 * Math.sin(ms / 2800)), o.pitch), ROOM);
  const t = still ? 1 : ease(clamp((ms - o.t0) / 900));
  // The old axes go with their table before the new ones come with theirs: halfway between, three arrows can lie in one plane.
  const now = t < 0.5 ? o.from : o.axes;
  const there = Math.abs(2 * t - 1);
  const own = now === OWN;
  const tall = b.h > b.w * 1.1;
  const pic = mini ? b : tall ? { x: b.x, y: b.y, w: b.w, h: b.h * 0.56 } : { x: b.x, y: b.y, w: b.w * 0.58, h: b.h };
  const [cx, cy] = [pic.x + pic.w / 2, pic.y + pic.h / 2];
  const R = Math.min(pic.w, pic.h) * 0.46;
  const see = (q) => {
    const r = apply(V, q);
    return [cx + r[0] * R, cy - r[1] * R, r[2]];
  };
  const w = apply(M, o.v);
  const far = Math.max(size(w), size(o.v), 0.01);
  // The axes are drawn as lines through zero, and the arrow on each is one step along it.
  const step = 0.42 / Math.max(1, Math.min(...now.map(size)));
  faded(g, there, () =>
    now.forEach((e, k) => {
      const d = unit(e);
      line(g, [see(scale(d, -1)), see(d)], SORT[k], mini ? 1 : 1.4);
      for (let n = 1; mini ? 0 : n * step * size(e) < 1; n++) [1, -1].forEach((s) => dot(g, ...see(scale(e, s * n * step)).slice(0, 2), 2, SORT[k]));
      arrow(g, see([0, 0, 0]), see(scale(e, step)), SORT[k], mini ? 3 : 5);
    }),
  );
  const [A, B] = [see(scale(o.v, 0.95 / far)), see(scale(w, 0.95 / far))];
  arrow(g, see([0, 0, 0]), A, INK, mini ? 2 : 3.6);
  arrow(g, see([0, 0, 0]), B, RED, mini ? 2 : 3.6);
  if (mini) return;
  const f = narrow ? 15 : 20;
  label(g, "v", clamp(A[0] - 14, pic.x + 8, pic.x + pic.w - 8), clamp(A[1] - 8, pic.y + 14, pic.y + pic.h), f, INK, 600);
  label(g, "Mv", clamp(B[0] + 20, pic.x + 14, pic.x + pic.w - 14), clamp(B[1] - 10, pic.y + 14, pic.y + pic.h), f, RED, 600);
  const T = seen(now);
  const box = tall ? { x: b.x, y: b.y + b.h * 0.6, w: b.w, h: b.h * 0.4 } : { x: b.x + b.w * 0.61, y: b.y, w: b.w * 0.39, h: b.h };
  const s = tall ? Math.min(box.w * 0.15, box.h * 0.27) : Math.min(box.w / 3.1, box.h * 0.14, 62);
  const near = tall || narrow;
  const px = s * 0.5;
  const gx = tall ? box.x + 6 : box.x + (box.w - 3 * s) / 2;
  const gy = near ? box.y + 22 : box.y + box.h * 0.2;
  label(g, own ? "on the kept directions" : now !== AXES[0] ? "on these axes" : "on good, middling, poor", gx + 1.5 * s, gy - (near ? 8 : 16), near ? 13 : 17, INK, 400, "center", tall ? 3.6 * s : box.w);
  faded(g, there, () => grid(g, T, gx, gy, s, px, (i, j) => (i === j ? RED : INK)));
  const facts = [["9", "sum along the diagonal"], ["20", "sum of the small determinants"], ["12", "volume of the box"]];
  const small = T[0][0] * T[1][1] - T[0][1] * T[1][0] + T[1][1] * T[2][2] - T[1][2] * T[2][1] + T[0][0] * T[2][2] - T[0][2] * T[2][0];
  const n = [T[0][0] + T[1][1] + T[2][2], small, volume(T)];
  facts.forEach(([, what], i) => {
    const x = tall ? gx + 3 * s + 22 : box.x + 6;
    const y = tall ? gy + 14 + i * s * 1.12 : gy + 3 * s + (narrow ? 26 : 54) + i * Math.min(62, box.h * 0.12);
    const wide = b.x + b.w - x;
    label(g, whole(n[i]), x, y, near ? 19 : 27, RED, 600, "left");
    label(g, what, tall ? x : x + (narrow ? 26 : 42), tall ? y + 15 : y, near ? 12.5 : 16, INK, 400, "left", tall ? wide : wide - (narrow ? 26 : 42));
  });
};

// ── The walk by chance ───────────────────────────────────────────────────────────────────────
const LONG = [7, 8, 5];
const chances = (pen, b, mini) => {
  const { g, o, ms, narrow } = pen;
  const foot = mini ? 0 : narrow ? 62 : 92;
  const h = b.h - foot;
  const r = Math.min(b.w * 0.155, h * 0.185);
  const mid = [b.x + b.w / 2, b.y + h / 2];
  const C = [[-1, 0.82], [0, -0.98], [1, 0.82]].map(([x, y]) => [mid[0] + x * Math.min(b.w * 0.33, h * 0.42), mid[1] + y * (h / 2 - r - (mini ? 2 : 20))]);
  if (!mini) o.places = C.map((c) => [...c, r * 1.15]);
  for (let i = 0; i < 3; i++)
    for (let j = 0; j < 3; j++) {
      if (i === j) continue;
      const [a, c] = [C[i], C[j]];
      const l = Math.hypot(c[0] - a[0], c[1] - a[1]);
      const [u, v] = [(c[0] - a[0]) / l, (c[1] - a[1]) / l];
      const off = r * 0.26;
      const [p, q] = [[a[0] + u * r * 1.12 - v * off, a[1] + v * r * 1.12 + u * off], [c[0] - u * r * 1.12 - v * off, c[1] - v * r * 1.12 + u * off]];
      arrow(g, p, q, "#A98A72", (mini ? 0.9 : 1.7) * M[i][j]);
      if (!mini && !narrow) label(g, `${M[i][j]}⁄6`, mix(p[0], q[0], 0.5) - v * 17, mix(p[1], q[1], 0.5) + u * 17 + 5, 16, INK, 400);
    }
  C.forEach((c, i) => {
    dot(g, c[0], c[1], r, WOOD);
    g.lineWidth = mini ? 1 : 2;
    g.strokeStyle = INK;
    g.stroke();
    if (!mini && !narrow) label(g, `stays: ${M[i][i]}⁄6`, c[0], i === 1 ? c[1] - r - 9 : c[1] + r + 19, 15, INK, 400);
  });
  const since = 1150 - (o.next - ms);
  const t = still || !o.walked ? 1 : clamp(since / 800);
  o.walk.forEach((a) => {
    const [p, q] = [C[a.was], C[a.at]];
    const late = clamp(t * 1.5 - a.d * 0.5);
    const e = ease(late);
    const [dx, dy] = [Math.cos(a.a) * a.d * r * 0.9, Math.sin(a.a) * a.d * r * 0.9];
    const bow = Math.sin(Math.PI * e) * 0.12;
    dot(g, mix(p[0], q[0], e) + dx - (q[1] - p[1]) * bow, mix(p[1], q[1], e) + dy + (q[0] - p[0]) * bow, mini ? 1.3 : narrow ? 2.2 : 3.2, SORT[a.at]);
  });
  if (mini) return;
  const n = [0, 1, 2].map((k) => o.walk.filter((a) => a.at === k).length);
  const y = b.y + b.h - foot + (narrow ? 18 : 34);
  let x = b.x;
  const u = b.w / CROWD;
  const thick = narrow ? 14 : 20;
  n.forEach((k, i) => {
    g.fillStyle = SORT[i];
    g.fillRect(x, y, k * u, thick);
    if (k > 12) label(g, String(k), x + (k * u) / 2, y + thick * 0.8, narrow ? 13 : 17, BACK, 600);
    x += k * u;
  });
  [70, 150].forEach((k) => line(g, [[b.x + k * u, y - 6], [b.x + k * u, y + thick + 6]], RED, 3));
  label(g, `after ${o.walked} ${o.walked === 1 ? "step" : "steps"}; the marks stand at 70, 80 and 50 of 200`, b.x + b.w / 2, y + thick + (narrow ? 22 : 30), narrow ? 14 : 17, INK, 400, "center", b.w);
};

// ── All six ──────────────────────────────────────────────────────────────────────────────────
const wall = (pen, b) => {
  const { g, narrow } = pen;
  const tall = b.h > b.w * 1.15;
  const [C, R] = tall ? [2, 3] : [3, 2];
  const gap = narrow ? 8 : 14;
  const [w, h] = [(b.w - gap * (C - 1)) / C, (b.h - gap * (R - 1)) / R];
  const f = narrow ? 11 : 14;
  [field, boxes, ball, walk, axes, chances].forEach((paint, i) => {
    const [x, y] = [b.x + (i % C) * (w + gap), b.y + Math.floor(i / C) * (h + gap)];
    g.fillStyle = "#52321F";
    g.beginPath();
    g.roundRect(x, y, w, h, 8);
    g.fill();
    g.save();
    g.beginPath();
    g.rect(x, y, w, h);
    g.clip();
    const m = narrow ? 8 : 12;
    paint(pen, { x: x + m, y: y + m, w: w - 2 * m, h: h - 2 * m - f - 4 }, true);
    label(g, ["1 · 2 · 6 = 12"][i - 1] ?? ["6 bundles in each lot", "", "6, 2 and 1 stay", "(M−1)(M−2)(M−6) = 0", "1 + 2 + 6 = 9", "7 ∶ 8 ∶ 5, kept by 6"][i], x + w / 2, y + h - (narrow ? 6 : 9), f, INK, 400, "center", w - 10);
    g.restore();
  });
};

// ── The neighbours ───────────────────────────────────────────────────────────────────────────
const NEAR = [
  ["Groups", (g, r, s) => {
    // Three tables that only change places: a small group of tables.
    const k = Math.floor(s / 1.6) % 3;
    for (let i = 0; i < 3; i++) for (let j = 0; j < 3; j++) (j === (i + k) % 3 ? dot(g, (j - 1) * r * 0.5, (i - 1) * r * 0.5, r * 0.19, RED) : dot(g, (j - 1) * r * 0.5, (i - 1) * r * 0.5, r * 0.06, INK));
  }],
  ["Fields", (g, r) => M.forEach((row, i) => row.forEach((n, j) => label(g, String(n % 2), (j - 1) * r * 0.55, (i - 1) * r * 0.55 + r * 0.17, r * 0.5, i === 1 ? INK : RED, 600)))],
  ["Rings", (g, r) => {
    // Of twelve totals one comes from whole numbers.
    for (let i = 0; i < 12; i++) dot(g, ((i % 4) - 1.5) * r * 0.45, (Math.floor(i / 4) - 1) * r * 0.48, r * 0.15, i ? "#A98A72" : RED);
  }],
  ["Geometry", (g, r, s) => {
    const k = 0.35 * Math.sin(s * 0.8);
    for (let i = -2; i <= 2; i++) {
      line(g, [[-r * 0.7 + k * i * r * 0.35, i * r * 0.35], [r * 0.7 + k * i * r * 0.35, i * r * 0.35]], INK, r * 0.035);
      line(g, [[i * r * 0.35 - k * r * 0.7, -r * 0.7], [i * r * 0.35 + k * r * 0.7, r * 0.7]], RED, r * 0.035);
    }
  }],
  ["Analysis", (g, r, s) => {
    const f = (x) => 0.5 * Math.sin(2.6 * x) - 0.15 * x;
    line(g, [...Array(41).keys()].map((i) => [(i / 20 - 1) * r * 0.9, -f(i / 20 - 1) * r]), INK, r * 0.05);
    const x = 0.6 * Math.sin(s * 0.6);
    const d = 1.3 * Math.cos(2.6 * x) - 0.15;
    const l = 0.5 / Math.hypot(1, d);
    line(g, [-l, l].map((h) => [(x + h) * r * 0.9, -(f(x) + d * h) * r]), RED, r * 0.07);
    dot(g, x * r * 0.9, -f(x) * r, r * 0.09, RED);
  }],
  ["Combinatorics", (g, r, s) => {
    const q = [[-0.7, -0.5], [0.1, -0.75], [0.75, -0.1], [0.3, 0.65], [-0.55, 0.5]].map((v) => scale(v, r));
    const way = [0, 1, 2, 3, 4, 0, 3, 1, 4];
    [[0, 1], [1, 2], [2, 3], [3, 4], [4, 0], [0, 3], [3, 1], [1, 4]].forEach(([i, j]) => line(g, [q[i], q[j]], INK, r * 0.04));
    q.forEach((v) => dot(g, ...v, r * 0.11, INK));
    const k = (s * 0.8) % 8;
    const [a, b] = [q[way[Math.floor(k)]], q[way[Math.floor(k) + 1]]];
    dot(g, mix(a[0], b[0], ease(k % 1)), mix(a[1], b[1], ease(k % 1)), r * 0.17, RED);
  }],
  ["Physics", (g, r, s) => {
    [-0.55, 0.05, 0.6].forEach((y, i) => line(g, [[-r * 0.7, y * r], [r * 0.7, y * r]], Math.floor(s / 1.3) % 3 === i ? RED : INK, r * 0.06));
    dot(g, 0, [-0.55, 0.05, 0.6][Math.floor(s / 1.3) % 3] * r - r * 0.16, r * 0.13, RED);
  }],
];
const around = ({ g, o, ms, narrow }, b) => {
  const list = (o.near ??= [...o.stops[8].querySelectorAll("li")]);
  let own = -1;
  list.forEach((li, i) => {
    if (li.getBoundingClientRect().top < innerHeight * (narrow ? 0.8 : 0.55)) own = i;
  });
  const [cx, cy] = [b.x + b.w / 2, b.y + b.h / 2];
  const r = Math.min(b.w / 7.6, b.h / 8);
  o.glow ??= Array(7).fill(0);
  NEAR.forEach(([name, paint], i) => {
    o.glow[i] = still ? Number(i === own) : mix(o.glow[i], Number(i === own), 0.12);
    const a = (TAU * i) / 7 - Math.PI / 2;
    const [x, y] = [cx + (b.w / 2 - r * 1.15) * Math.cos(a), cy + (b.h / 2 - r * 1.3) * Math.sin(a) * 1.04];
    const big = 1 + 0.22 * o.glow[i];
    faded(g, own < 0 ? 0.9 : mix(0.4, 1, o.glow[i]), () => {
      line(g, [[mix(cx, x, 0.42), mix(cy, y, 0.42)], [mix(cx, x, 0.55), mix(cy, y, 0.55)]], i === own ? RED : INK, i === own ? 3 : 1.2);
      g.translate(x, y - r * 0.12);
      label(g, name, 0, r * big + (narrow ? 11 : 17), narrow ? 12 : 16, i === own ? RED : INK, 600);
      g.scale(big * 0.9, big * 0.9);
      paint(g, r, still ? 0 : ms / 1000);
    });
  });
  const s = Math.min(b.w, b.h) * 0.075;
  grid(g, M, cx - 1.5 * s, cy - 1.5 * s, s, s * 0.6, (i, j) => SORT[j]);
};
