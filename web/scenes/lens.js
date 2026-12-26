// The derivative: a curve, a point on it that one can move, and a lens that goes nearer.
import { clamp, ease, hint, mix, past, seg, still, used } from "./engine.js";

const BACK = "#DFDAEE";
const INK = "#1D1736";
const RED = "#C4311E";
const VIOLET = "#5B45C9";
const GLASS = "#FBF9FF";
const YELLOW = "#FFC83A";
const FACE = "Brygada, serif";
const TAU = 2 * Math.PI;

// ── The curves, each with its slope and how that changes ─────────────────────────────────────
const tent = (x) => Math.abs(x - Math.round(x));
const takagi = (x) => {
  let s = 0;
  for (let k = 0; k < 44; k++) s += tent(x * 2 ** k) / 2 ** k;
  return s;
};
const CURVES = {
  smooth: { f: (x) => 0.9 * Math.sin(1.3 * x) + 0.35 * Math.sin(3.1 * x + 1), from: -3, to: 3, d: (x) => 1.17 * Math.cos(1.3 * x) + 1.085 * Math.cos(3.1 * x + 1), e: (x) => -1.521 * Math.sin(1.3 * x) - 3.3635 * Math.sin(3.1 * x + 1) },
  corner: { f: (x) => 0.35 * x + 0.9 * Math.abs(x) - 0.12 * x * x, from: -2, to: 2 },
  rough: { f: takagi, from: 0, to: 1 },
};
const PARABOLA = { f: (x) => x * x - 2, from: -0.3, to: 2.2 };
const HILL = (x) => Math.max(1e-300, (1 - 0.5 * x * x + 0.28 * x * x * x) * Math.exp(-0.18 * x ** 4));
const NEEDLE = { from: -1.25, to: 1.45 };
const FLAT = { f: (x) => (x ? Math.exp(-1 / (x * x)) : 0), from: -3, to: 3 };

/** The maps of the plane, with their tables. */
const MAPS = {
  turn: { f: (x, y) => [x * x - y * y, 2 * x * y], d: (x, y) => [2 * x, -2 * y, 2 * y, 2 * x], box: [0, 0, 1.5, 1.5], out: [-2.3, 0, 2.3, 4.5], at: [0.9, 0.6] },
  wave: { f: (x, y) => [x + 0.28 * Math.sin(3 * y), y + 0.28 * Math.sin(3 * x)], d: (x, y) => [1, 0.84 * Math.cos(3 * y), 0.84 * Math.cos(3 * x), 1], box: [-1, -1, 1, 1], out: [-1.35, -1.35, 1.35, 1.35], at: [0.3, 0.55] },
  fold: { f: (x, y) => [x + 0.25 * y, y * y + 0.15 * x], d: (_, y) => [1, 0.25, 0.15, 2 * y], box: [-1, -1, 1, 1], out: [-1.35, -0.7, 1.35, 1.65], at: [0.2, 0.45] },
};

const newton = (n) => {
  let x = 1;
  for (let i = 0; i < n; i++) x = (x + 2 / x) / 2;
  return x;
};

/** The same as an exact fraction, rounded to sixteen places. */
const newtonDigits = (n) => {
  let [p, q] = [1n, 1n];
  for (let i = 0; i < n; i++) [p, q] = [p * p + 2n * q * q, 2n * p * q];
  const all = `${(2n * p * 10n ** 16n + q) / (2n * q)}`;
  return `${all.slice(0, -16)}.${all.slice(-16)}`;
};
/** Two places, and a small number that is not zero in powers of ten. */
const figure = (v) => {
  if (Math.abs(v) < 1e-9) return v ? "≈ 0" : "0";
  if (Math.abs(v) >= 0.005) return v.toFixed(2).replace("-", "−");
  const e = Math.floor(Math.log10(Math.abs(v)));
  const m = (v / 10 ** e).toFixed(1).replace("-", "−");
  return `${m}·10${[...String(e)].map((c) => (c === "-" ? "⁻" : "⁰¹²³⁴⁵⁶⁷⁸⁹"[c])).join("")}`;
};

export default {
  setup() {
    const o = this;
    Object.assign(o, { curve: "smooth", points: { smooth: -0.62, corner: 0, rough: 0.29 }, goal: 0, near: 0, begun: performance.now(), chain: 1.15, halves: 0, half: 0, steps: 0, step: 0, twice: 0, factor: 0, map: "turn", spot: { turn: [0.9, 0.6], wave: [0.3, 0.55], fold: [0.2, 0.45] }, grips: [], free: false });
    const kind = (key) => () => Object.assign(o, { curve: key, near: 0, goal: key === "smooth" ? 6 : 9 });
    const act = {
      near: () => Object.assign(o, { goal: Math.min(20, o.goal + 2), free: true }),
      far: () => Object.assign(o, { goal: Math.max(0, o.goal - 2), free: true }),
      smooth: kind("smooth"),
      corner: kind("corner"),
      rough: kind("rough"),
      halve: () => (o.halves = Math.min(9, o.halves + 1)),
      whole: () => (o.halves = 0),
      step: () => (o.steps = Math.min(4, o.steps + 1)),
      again: () => Object.assign(o, { steps: 0, step: 0 }),
      power: () => (o.twice = Math.min(10, o.twice + 1)),
      first: () => (o.twice = 0),
    };
    for (const key of Object.keys(MAPS)) act[key] = () => (o.map = key);
    o.act = act;
    o.el.addEventListener("click", (e) => act[e.target.closest?.("[data-do]")?.dataset.do]?.());

    const at = (e) => {
      const r = o.cv.getBoundingClientRect();
      return [e.clientX - r.left, e.clientY - r.top];
    };
    const under = ([x, y]) => o.grips.find((k) => x > k.x && x < k.x + k.w && y > k.y && y < k.y + k.h);
    const follow = (e) => {
      const q = at(e);
      if (o.held) {
        used.lens = true;
        o.held.move(...q);
      } else o.cv.style.cursor = under(q) ? "grab" : "";
    };
    o.cv.addEventListener("pointerdown", (e) => {
      o.held = under(at(e));
      if (!o.held) return;
      o.cv.setPointerCapture(e.pointerId);
      follow(e);
    });
    o.cv.addEventListener("pointermove", follow);
    for (const end of ["pointerup", "pointercancel"]) o.cv.addEventListener(end, () => (o.held = null));
  },

  draw(p) {
    const o = this;
    const g = o.cv.getContext("2d");
    const ms = performance.now();
    g.setTransform(o.d, 0, 0, o.d, 0, 0);
    g.fillStyle = BACK;
    g.fillRect(0, 0, o.w, o.h);
    o.grips = [];
    const box = { ...o.r };
    const pen = { g, o, ms, small: o.narrow, size: o.narrow ? 14 : 19 };
    const on = (i) => clamp(1 - 2.4 * Math.abs(p - i));
    const show = (alpha, f) => {
      if (alpha <= 0.01) return;
      g.save();
      g.globalAlpha *= alpha;
      f();
      g.restore();
    };
    // Which curve stands under the lens is decided by the sentence that is being read, unless a reader chooses.
    const here = Math.round(p) === 1 ? (past(o, "rough") > 80 ? "rough" : past(o, "corner") > 0 ? "corner" : "smooth") : "smooth";
    if (here !== o.told) {
      o.told = here;
      o.act[here]();
      if (Math.round(p) === 0) o.goal = 0;
    }
    if (p < 0.4 && !o.free && ms - o.begun > 1800) o.goal = 6;
    // The rates are for a sixtieth of a second.
    const beat = Math.min(6, (ms - (o.then ?? ms)) / 16.7);
    o.then = ms;
    const slow = (now, goal, speed, rate = speed * beat) => (still ? goal : now + clamp(goal - now, -rate, rate));
    o.near = slow(o.near, o.goal, 0.022);
    o.half = slow(o.half, o.halves, 0.03);
    o.step = slow(o.step, o.steps, 0.02);
    o.factor = slow(o.factor, o.twice, 0.03);

    show(Math.max(on(0), on(1)), () => lens(pen, box));
    show(on(2), () => chain(pen, box));
    const area = seg(past(o, "area"), -40, 120);
    if (past(o, "halve") > 60 && !o.halved) {
      o.halved = true;
      o.halves = Math.max(o.halves, 1);
    }
    show(on(3) * (1 - area), () => halving(pen, box));
    show(on(3) * area, () => strip(pen, box, clamp((past(o, "area") - 60) / 420)));
    if (past(o, "newton") > 0 && !o.stepped) {
      o.stepped = true;
      o.steps = Math.max(o.steps, 1);
    }
    show(on(4), () => pretend(pen, box));
    show(on(5), () => second(pen, box, seg(past(o, "parabola"), -80, 80)));
    if (past(o, "bell") > 0 && !o.rung) {
      o.rung = true;
      o.twice = Math.max(o.twice, 5);
    }
    show(on(6), () => bell(pen, box));
    show(on(7), () => plane(pen, box));
    show(on(8), () => flat(pen, box, clamp((past(o, "flat") + 40) / 300)));
  },
};

// ── Tools ────────────────────────────────────────────────────────────────────────────────────
const word = (g, text, x, y, size, colour = INK, align = "center", weight = 400) => {
  g.font = `${weight} ${size}px ${FACE}`;
  g.textAlign = align;
  g.fillStyle = colour;
  g.fillText(text, x, y);
};
const line = (g, points, colour, width, dash = []) => {
  g.beginPath();
  points.forEach((q, i) => (i ? g.lineTo(...q) : g.moveTo(...q)));
  g.strokeStyle = colour;
  g.lineWidth = width;
  g.setLineDash(dash);
  g.stroke();
  g.setLineDash([]);
};
const dot = (g, x, y, r, colour) => {
  g.beginPath();
  g.arc(x, y, r, 0, TAU);
  g.fillStyle = colour;
  g.fill();
};
const sample = (f, from, to, n) => [...Array(n + 1).keys()].map((i) => from + ((to - from) * i) / n).map((x) => [x, f(x)]);
/** The whole curve in a box, equally enlarged both ways; the map from its numbers to the picture. */
const frame = (b, curve, samples = 360) => {
  const P = (curve.points ??= sample(curve.f, curve.from, curve.to, samples));
  const [low, high] = [Math.min(...P.map((q) => q[1])), Math.max(...P.map((q) => q[1]))];
  const s = Math.min(b.w / (curve.to - curve.from), b.h / (high - low));
  const [x0, y0] = [b.x + b.w / 2 - (s * (curve.to + curve.from)) / 2, b.y + b.h / 2 + (s * (low + high)) / 2];
  return { s, P, to: ([x, y]) => [x0 + s * x, y0 - s * y], back: (X) => (X - x0) / s };
};
/** A round glass; what is drawn in it is cut at its rim. */
const glass = (g, x, y, r, paint) => {
  g.save();
  g.beginPath();
  g.arc(x, y, r, 0, TAU);
  g.fillStyle = GLASS;
  g.fill();
  g.clip();
  line(g, [[x - r, y], [x + r, y]], "rgba(29,23,54,.14)", 1);
  line(g, [[x, y - r], [x, y + r]], "rgba(29,23,54,.14)", 1);
  paint();
  g.restore();
  g.beginPath();
  g.arc(x, y, r, 0, TAU);
  g.strokeStyle = INK;
  g.lineWidth = Math.max(4, r * 0.035);
  g.stroke();
};
/** The two edges of the light that goes from the small circle up to the glass. */
const rays = (g, a, ra, b, rb) => {
  const d = Math.hypot(b[0] - a[0], b[1] - a[1]);
  if (d < rb) return;
  const t = Math.atan2(b[1] - a[1], b[0] - a[0]);
  const c = Math.acos(clamp((ra - rb) / d, -1, 1));
  g.beginPath();
  g.moveTo(a[0] + ra * Math.cos(t + c), a[1] + ra * Math.sin(t + c));
  g.lineTo(b[0] + rb * Math.cos(t + c), b[1] + rb * Math.sin(t + c));
  g.lineTo(b[0] + rb * Math.cos(t - c), b[1] + rb * Math.sin(t - c));
  g.lineTo(a[0] + ra * Math.cos(t - c), a[1] + ra * Math.sin(t - c));
  g.closePath();
  g.fillStyle = "rgba(251,249,255,.45)";
  g.fill();
};
const parts = (b, small) => {
  const r = Math.min(b.w * 0.44, b.h * (small ? 0.3 : 0.31));
  return { r, x: b.x + b.w / 2, y: b.y + r + 4, low: { x: b.x + 8, y: b.y + 2 * r + b.h * 0.09, w: b.w - 16, h: b.h - 2 * r - b.h * 0.12 } };
};
const times = (M) => (M < 1000 ? String(Math.round(M)) : String(Math.round(M)).replace(/\B(?=(\d{3})+$)/g, " "));

/** The curve under a point that can be moved, with the lens above it. */
const under = (pen, b, curve, a, move, inside, reach) => {
  const { g, o, small } = pen;
  const L = parts(b, small);
  const m = frame(L.low, curve, curve.f === takagi ? 1024 : 360);
  const [X, Y] = m.to([a, curve.f(a)]);
  rays(g, [X, Y], Math.max(4, reach * m.s), [L.x, L.y], L.r);
  line(g, m.P.map(m.to), INK, small ? 2 : 2.8);
  g.beginPath();
  g.arc(X, Y, Math.max(4, reach * m.s), 0, TAU);
  g.strokeStyle = RED;
  g.lineWidth = 2;
  g.stroke();
  dot(g, X, Y, small ? 6 : 7, RED);
  glass(g, L.x, L.y, L.r, () => inside(L));
  if (move) {
    o.grips.push({ x: L.low.x - 10, y: L.low.y - 24, w: L.low.w + 20, h: L.low.h + 48, move: (x) => move(clamp(m.back(x), curve.from + 0.02 * (curve.to - curve.from), curve.to - 0.02 * (curve.to - curve.from))) });
    hint(g, "lens", "Drag the point", L.x, L.low.y + L.low.h + (small ? 16 : 30), 1, INK, `${pen.size}px ${FACE}`);
  }
  return L;
};

const lens = (pen, b) => {
  const { g, o, size, small } = pen;
  const curve = CURVES[o.curve];
  const wide = (curve.to - curve.from) * 0.13;
  const M = 2 ** o.near;
  const a = o.points[o.curve];
  const L = under(pen, b, curve, a, (x) => (o.points[o.curve] = x), (l) => {
    const n = o.curve === "rough" ? 700 : 260;
    const s = l.r / wide;
    const P = [...Array(n + 1).keys()].map((i) => (2 * i) / n - 1).map((t) => [l.x + t * l.r, l.y - M * s * (curve.f(a + (t * wide) / M) - curve.f(a))]);
    if (curve.d) {
      const k = curve.d(a);
      line(g, [[l.x - l.r, l.y + k * l.r], [l.x + l.r, l.y - k * l.r]], VIOLET, 1.6, [7, 6]);
    }
    line(g, P, INK, small ? 2.4 : 3.6);
    dot(g, l.x, l.y, small ? 5 : 7, RED);
  }, wide / M);
  word(g, `${times(M)} ×`, L.x + L.r * 0.78, L.y - L.r * 0.8, size * 1.15, INK, "left", 600);
  if (curve.d && o.near > 4.5) word(g, `slope ${curve.d(a).toFixed(2).replace("-", "−")}`, L.x + L.r * 0.8, L.y + L.r * 0.88, size, VIOLET, "left");
};

/** Three number lines, and equal steps that are stretched twice. */
const chain = (pen, b) => {
  const { g, o, size, small } = pen;
  const f = (x) => 0.45 * x * x + 0.15;
  const h = (y) => 2.3 * Math.log(1 + y);
  const a = o.chain;
  const [m, n] = [0.9 * a, 2.3 / (1 + f(a))];
  const s = b.w / 3;
  const X = (v) => b.x + v * s;
  const rows = [0.16, 0.5, 0.84].map((t) => b.y + b.h * t);
  const step = 0.07;
  const marks = [...Array(9).keys()].map((i) => a + (i - 4) * step);
  const all = marks.map((x) => [x, f(x), h(f(x))]);
  for (let i = 0; i < 8; i++)
    for (let k = 0; k < 2; k++) {
      g.beginPath();
      g.moveTo(X(all[i][k]), rows[k]);
      g.lineTo(X(all[i + 1][k]), rows[k]);
      g.lineTo(X(all[i + 1][k + 1]), rows[k + 1]);
      g.lineTo(X(all[i][k + 1]), rows[k + 1]);
      g.closePath();
      g.fillStyle = i % 2 ? "rgba(91,69,201,.30)" : "rgba(255,200,58,.55)";
      g.fill();
    }
  rows.forEach((y, k) => {
    line(g, [[b.x, y], [b.x + b.w, y]], INK, 2);
    all.forEach((q, i) => line(g, [[X(q[k]), y - (i === 4 ? 0 : 7)], [X(q[k]), y + (i === 4 ? 0 : 7)]], INK, 2));
    dot(g, X(all[4][k]), y, 8, RED);
    word(g, "xyz"[k], b.x, y - 12, size * 1.2, INK, "left");
  });
  const side = b.x + b.w;
  word(g, `m = ${m.toFixed(2)}`, side, (rows[0] + rows[1]) / 2 + 6, size * 1.1, VIOLET, "right", 600);
  word(g, `n = ${n.toFixed(2)}`, side, (rows[1] + rows[2]) / 2 + 6, size * 1.1, VIOLET, "right", 600);
  word(g, `both together: ${(m * n).toFixed(2)}`, side, rows[2] + (small ? 30 : 42), size * 1.1, RED, "right", 600);
  o.grips.push({ x: b.x, y: rows[0] - 34, w: b.w, h: 68, move: (x) => (o.chain = clamp((x - b.x) / s, 0.35, 2)) });
  hint(g, "lens", "Drag the point", X(a), rows[0] - 22, 1, INK, `${size}px ${FACE}`);
};

/** One half after another, always the one with the steeper chord, seen so large that it fills the picture. */
const HALF = (() => {
  const { f } = CURVES.smooth;
  const own = [[-2.55, 1.35]];
  for (let i = 0; i < 10; i++) {
    const [u, v] = own[i];
    const c = (u + v) / 2;
    own.push((f(c) - f(u)) / (c - u) >= (f(v) - f(c)) / (v - c) ? [u, c] : [c, v]);
  }
  return own.map(([u, v]) => ({ u, v, slope: (f(v) - f(u)) / (v - u) }));
})();
const halving = (pen, b) => {
  const { g, o, size } = pen;
  const { f } = CURVES.smooth;
  const i = Math.min(8, Math.floor(o.half));
  const t = ease(clamp(o.half - i));
  const [A, B] = [HALF[i], HALF[i + 1]];
  const view = ({ u, v }) => ({ c: (u + v) / 2, wide: v - u });
  const [va, vb] = [view(A), view(B)];
  const wide = Math.exp(mix(Math.log(va.wide), Math.log(vb.wide), t));
  const k = t === 0 ? 0 : (va.wide - wide) / (va.wide - vb.wide);
  const c = mix(va.c, vb.c, k);
  const s = (b.w * 0.8) / wide;
  const inner = { ...b, h: b.h * 0.8 };
  const middle = (mix(f(A.u), f(B.u), k) + mix(f(A.v), f(B.v), k)) / 2;
  const to = (x, y) => [b.x + b.w / 2 + s * (x - c), inner.y + inner.h / 2 - s * (y - middle)];
  g.save();
  g.beginPath();
  g.rect(inner.x, inner.y, inner.w, inner.h);
  g.clip();
  line(g, sample(f, c - wide * 0.63, c + wide * 0.63, 260).map((q) => to(...q)), INK, 3);
  const chord = ({ u, v }, colour, w, alpha) => {
    g.save();
    g.globalAlpha *= alpha;
    for (const x of [u, v]) line(g, [[to(x, 0)[0], inner.y], [to(x, 0)[0], inner.y + inner.h]], colour, 1, [3, 5]);
    line(g, [to(u, f(u)), to(v, f(v))], colour, w);
    for (const x of [u, v]) dot(g, ...to(x, f(x)), 6, colour);
    g.restore();
  };
  chord(A, VIOLET, 2.5, 1 - 0.75 * t);
  if (t > 0) chord(B, RED, 3.5, t);
  else chord(A, RED, 3.5, 1);
  g.restore();
  const now = Math.round(o.half);
  word(g, now ? `halved ${now} time${now > 1 ? "s" : ""}` : "the whole chord", b.x, b.y + b.h * 0.9, size * 1.1, INK, "left");
  word(g, `slope ${HALF[now].slope.toFixed(4).replace("-", "−")}`, b.x + b.w, b.y + b.h * 0.9, size * 1.25, RED, "right", 600);
  if (now) word(g, `before: ${HALF[now - 1].slope.toFixed(4).replace("-", "−")}`, b.x + b.w, b.y + b.h * 0.9 + size * 1.4, size * 0.95, VIOLET, "right");
};

/** The area under a curve grows by a strip whose height is the curve. */
const strip = (pen, b, t) => {
  const { g, size } = pen;
  const f = (x) => 1.15 + 0.55 * Math.sin(1.7 * x + 0.4) + 0.12 * x;
  const whole = (x) => 1.15 * x - (0.55 / 1.7) * (Math.cos(1.7 * x + 0.4) - Math.cos(0.4)) + 0.06 * x * x;
  const end = 4;
  const x = 0.5 + 3 * t;
  const step = 0.16;
  const rows = [{ y: b.y + b.h * 0.46, s: (b.h * 0.36) / 2.2, f, name: "f" }, { y: b.y + b.h * 0.95, s: (b.h * 0.36) / whole(end), f: whole, name: "F, the area so far" }];
  const X = (v) => b.x + (b.w * v) / end;
  const fill = (to, from, colour) => {
    g.beginPath();
    g.moveTo(X(from), rows[0].y);
    for (const [u, v] of sample(f, from, to, 90)) g.lineTo(X(u), rows[0].y - rows[0].s * v);
    g.lineTo(X(to), rows[0].y);
    g.closePath();
    g.fillStyle = colour;
    g.fill();
  };
  fill(x, 0, "rgba(91,69,201,.30)");
  fill(x + step, x, YELLOW);
  rows.forEach((r) => {
    line(g, [[b.x, r.y], [b.x + b.w, r.y]], INK, 1.4);
    line(g, sample(r.f, 0, end, 200).map(([u, v]) => [X(u), r.y - r.s * v]), INK, 3);
    word(g, r.name, b.x + 4, r.y - b.h * 0.385, size * 1.1, INK, "left");
  });
  const low = rows[1];
  const Y = low.y - low.s * whole(x);
  line(g, [[X(x), rows[0].y], [X(x), Y]], RED, 1.2, [3, 5]);
  line(g, [[X(x), Y], [X(x + step), Y]], RED, 2);
  line(g, [[X(x + step), Y], [X(x + step), low.y - low.s * whole(x + step)]], RED, 4);
  const [dx, k] = [0.6, f(x)];
  line(g, [[X(x - dx), Y + low.s * k * dx], [X(x + dx), Y - low.s * k * dx]], VIOLET, 2, [7, 6]);
  dot(g, X(x), Y, 7, RED);
  dot(g, X(x), rows[0].y - rows[0].s * f(x), 7, RED);
  word(g, `height ${k.toFixed(2)}`, X(x) + (t > 0.6 ? -12 : 26), rows[0].y - rows[0].s * f(x) - 14, size, RED, t > 0.6 ? "right" : "left", 600);
  word(g, `slope ${k.toFixed(2)}`, X(x) + (t > 0.6 ? -14 : 26), Y + (t > 0.6 ? -14 : 28), size, RED, t > 0.6 ? "right" : "left", 600);
};

const pretend = (pen, b) => {
  const { g, o, size, small } = pen;
  const n = Math.min(3, Math.floor(o.step));
  const t = clamp(o.step - n);
  const digits = "1.4142135623730950";
  const upper = { ...b, h: b.h * (small ? 0.56 : 0.6) };
  // Each step is seen closer than the one before.
  const goal = Math.SQRT2;
  const wide = (k) => [2.1, 0.36, 0.0085, 0.0000075, 0.0000075][k];
  const W = Math.exp(mix(Math.log(wide(Math.min(n, 3))), Math.log(wide(Math.min(n + 1, 3))), ease(clamp(t * 2 - 1))));
  const c = goal + W * 0.12;
  const sx = upper.w / W;
  const sy = Math.min(sx, upper.h / (W * 2.83));
  const to = (x, y) => [upper.x + upper.w / 2 + sx * (x - c), upper.y + upper.h * 0.62 - sy * y];
  g.save();
  g.beginPath();
  g.rect(upper.x, upper.y, upper.w, upper.h);
  g.clip();
  line(g, [[upper.x, to(0, 0)[1]], [upper.x + upper.w, to(0, 0)[1]]], INK, 1.4);
  line(g, sample(PARABOLA.f, c - W / 2, c + W / 2, 200).map((q) => to(...q)), INK, 3);
  for (let k = 0; k <= n; k++) {
    const x = newton(k);
    const y = PARABOLA.f(x);
    line(g, [to(x, 0), to(x, y)], RED, 1.6, [3, 5]);
    dot(g, ...to(x, y), 7, RED);
    dot(g, ...to(x, 0), 5, RED);
    if (k < n || t > 0) {
      const z = newton(k + 1);
      const u = k < n ? 1 : ease(clamp(t * 2));
      line(g, [to(x, y), to(mix(x, z, u), mix(y, 0, u))], VIOLET, 3);
      if (u === 1) dot(g, ...to(z, 0), 6, RED);
    }
  }
  const [gx, gy] = to(goal, 0);
  line(g, [[gx, gy - 9], [gx, gy + 9]], INK, 3);
  word(g, "√2", gx, gy + 32, size * 1.1);
  g.restore();
  const row = small ? 19 : 32;
  const f = small ? 15.5 : 25;
  for (let k = 0; k <= Math.round(o.step); k++) {
    const v = newtonDigits(k);
    let same = 0;
    while (same < digits.length && v[same] === digits[same]) same++;
    const y = b.y + b.h * (small ? 0.64 : 0.68) + row * (k + 0.6);
    g.font = `600 ${f}px ${FACE}`;
    const x = b.x + b.w * 0.12;
    word(g, v.slice(0, same), x, y, f, RED, "left", 600);
    g.font = `600 ${f}px ${FACE}`;
    const w = g.measureText(v.slice(0, same)).width;
    word(g, v.slice(same, same + (k < 3 ? 9 : 4)), x + w, y, f, "rgba(29,23,54,.45)", "left");
  }
};

/** The lens that enlarges M times across and M² times upwards, after the line has been taken away. */
const second = (pen, b, t) => {
  const { g, o, size, small } = pen;
  const curve = CURVES.smooth;
  const a = o.points.smooth;
  const [k, c] = [curve.d(a), curve.e(a)];
  const wide = 0.75;
  const M = mix(1, 60, ease(t));
  const L = under(pen, b, curve, a, (x) => (o.points.smooth = x), (l) => {
    const s = l.r / wide;
    const P = sample((u) => {
      const h = u / M;
      return M * M * (curve.f(a + h) - curve.f(a) - k * h);
    }, -wide, wide, 240);
    line(g, sample((u) => (c / 2) * u * u, -wide, wide, 90).map(([u, v]) => [l.x + s * u, l.y - s * v]), VIOLET, 1.8, [7, 6]);
    line(g, P.map(([u, v]) => [l.x + s * u, l.y - s * v]), INK, small ? 2.4 : 3.6);
    dot(g, l.x, l.y, small ? 5 : 7, RED);
  }, wide / M);
  word(g, `${times(M)} × across`, L.x + L.r * 0.8, L.y - L.r * 0.86, size, INK, "left", 600);
  word(g, `${times(M * M)} × up`, L.x + L.r * 0.8, L.y - L.r * 0.86 + size * 1.25, size, INK, "left", 600);
  word(g, `c = ${c.toFixed(2).replace("-", "−")}`, L.x + L.r * 0.84, L.y + L.r * 0.88, size, VIOLET, "left");
};

const bell = (pen, b) => {
  const { g, o, size, small } = pen;
  const n = 2 ** o.factor;
  const L = parts(b, small);
  const f = (x) => HILL(x) ** n;
  const low = L.low;
  const X = (x) => low.x + ((x - NEEDLE.from) / (NEEDLE.to - NEEDLE.from)) * low.w;
  const s = low.w / (NEEDLE.to - NEEDLE.from);
  const wide = 3.4;
  const tall = Math.min(low.h, s * 1.1);
  const base = low.y + low.h;
  rays(g, [X(0), base - tall / 2], Math.max(6, Math.min((wide / Math.sqrt(n)) * s, tall * 0.6)), [L.x, L.y], L.r);
  line(g, [[low.x, base], [low.x + low.w, base]], INK, 1.2);
  const P = sample((x) => x, -1, 1, 300).map(([v]) => (v < 0 ? -1 : 1) * v * v).map((v) => (v < 0 ? -v * NEEDLE.from : v * NEEDLE.to));
  g.beginPath();
  g.moveTo(X(P[0]), base);
  P.forEach((x) => g.lineTo(X(x), base - tall * f(x)));
  g.lineTo(X(P.at(-1)), base);
  g.closePath();
  g.fillStyle = YELLOW;
  g.fill();
  line(g, P.map((x) => [X(x), base - tall * f(x)]), INK, 2.6);
  glass(g, L.x, L.y, L.r, () => {
    const u = L.r / wide;
    const [h, y0] = [L.r * 1.25, L.y + L.r * 0.6];
    const Q = sample((x) => f(x / Math.sqrt(n)), -wide, wide, 260);
    g.beginPath();
    g.moveTo(L.x - L.r, y0);
    Q.forEach(([x, y]) => g.lineTo(L.x + u * x, y0 - h * y));
    g.lineTo(L.x + L.r, y0);
    g.closePath();
    g.fillStyle = YELLOW;
    g.fill();
    line(g, Q.map(([x, y]) => [L.x + u * x, y0 - h * y]), INK, small ? 2.4 : 3.4);
    line(g, sample((x) => Math.exp((-x * x) / 2), -wide, wide, 140).map(([x, y]) => [L.x + u * x, y0 - h * y]), VIOLET, 1.8, [7, 6]);
  });
  word(g, `n = ${times(n)}`, L.x + L.r * 0.8, L.y - L.r * 0.84, size * 1.15, INK, "left", 600);
  word(g, "the bell", L.x + L.r * 0.86, L.y + L.r * 0.8, size, VIOLET, "left");
};

// ── The plane ────────────────────────────────────────────────────────────────────────────────
const plane = (pen, b) => {
  const { g, o, size, small } = pen;
  const map = MAPS[o.map];
  const [ax, ay] = o.spot[o.map];
  const gap = small ? 16 : 26;
  const half = (b.w - gap) / 2;
  const tall = small ? b.h * 0.5 : Math.min(half * 1.05, b.h * 0.5);
  const place = ([x0, y0, x1, y1], x) => {
    const s = Math.min(half / (x1 - x0), tall / (y1 - y0));
    const [ox, oy] = [x + half / 2 - (s * (x0 + x1)) / 2, b.y + tall / 2 + (s * (y0 + y1)) / 2];
    return { s, to: ([u, v]) => [ox + s * u, oy - s * v], back: (X, Y) => [(X - ox) / s, (oy - Y) / s] };
  };
  const [from, onto] = [place(map.box, b.x), place(map.out, b.x + half + gap)];
  const [x0, y0, x1, y1] = map.box;
  const N = 12;
  const at = (i, j) => [mix(x0, x1, i / N), mix(y0, y1, j / N)];
  for (let i = 0; i < N; i++)
    for (let j = 0; j < N; j++) {
      const edge = [];
      for (const [p, q, di, dj] of [[i, j, 1, 0], [i + 1, j, 0, 1], [i + 1, j + 1, -1, 0], [i, j + 1, 0, -1]]) for (let k = 0; k < 4; k++) edge.push(at(p + (di * k) / 4, q + (dj * k) / 4));
      const colour = (i + j) % 2 ? "rgba(91,69,201,.42)" : "rgba(255,200,58,.75)";
      for (const [m, f] of [[from, (v) => v], [onto, (v) => map.f(...v)]]) {
        g.beginPath();
        edge.forEach((v, k) => (k ? g.lineTo(...m.to(f(v))) : g.moveTo(...m.to(f(v)))));
        g.closePath();
        g.fillStyle = colour;
        g.fill();
        g.strokeStyle = INK;
        g.lineWidth = 0.7;
        g.stroke();
      }
    }
  const A = map.d(ax, ay);
  const image = map.f(ax, ay);
  const r = Math.min(half * 0.44, (b.h - tall) * (small ? 0.4 : 0.4));
  const y = b.y + tall + (b.h - tall) * 0.5;
  const M = 400;
  const cell = 0.34;
  [[from, [ax, ay], b.x + half / 2, (h) => h], [onto, image, b.x + half + gap + half / 2, (h) => map.f(ax + h[0] / M, ay + h[1] / M).map((v, i) => M * (v - image[i]))]].forEach(([m, q, x, f]) => {
    const [X, Y] = m.to(q);
    rays(g, [X, Y], 5, [x, y], r);
    dot(g, X, Y, small ? 6 : 7, RED);
    glass(g, x, y, r, () => {
      const s = r / 1.7;
      for (let i = -7; i < 7; i++)
        for (let j = -7; j < 7; j++) {
          g.beginPath();
          [[i, j], [i + 1, j], [i + 1, j + 1], [i, j + 1]].forEach(([u, v], k) => {
            const w = f([u * cell, v * cell]);
            const z = [x + s * w[0], y - s * w[1]];
            k ? g.lineTo(...z) : g.moveTo(...z);
          });
          g.closePath();
          g.fillStyle = (i + j) % 2 ? "rgba(91,69,201,.42)" : "rgba(255,200,58,.75)";
          g.fill();
        }
      dot(g, x, y, small ? 5 : 6, RED);
    });
  });
  const det = A[0] * A[3] - A[1] * A[2];
  if (!small) {
    const [tx, ty] = [b.x + b.w / 2, y + r + 78];
    // Where the determinant is small, two places would give it the wrong sign.
    const entry = (v) => (Math.abs(det) < 0.05 ? v.toFixed(4).replace("-", "−") : figure(v));
    word(g, `${entry(A[0])}  ${entry(A[1])}`, tx, ty - 24, 16, VIOLET);
    word(g, `${entry(A[2])}  ${entry(A[3])}`, tx, ty - 3, 16, VIOLET);
    if (Math.abs(det) < 0.05) word(g, "rounded to four places", tx, ty + 17, 14, VIOLET);
  }
  word(g, `determinant ${figure(det)}`, b.x + b.w / 2, y + r + (small ? 14 : 30), size, RED, "center", 600);
  o.grips.push({
    x: b.x - 8,
    y: b.y - 8,
    w: half + 16,
    h: tall + 16,
    move: (X, Y) => {
      const [u, v] = from.back(X, Y);
      o.spot[o.map] = [clamp(u, x0, x1), clamp(v, y0, y1)];
    },
  });
  const [hx, hy] = from.to([ax, ay]);
  hint(g, "lens", "Drag", hx, hy - 14, 1, INK, `${size}px ${FACE}`);
};

/** A function that every lens at 0 takes for nothing. */
const flat = (pen, b, t) => {
  const { g, size, small } = pen;
  const M = 2 ** mix(0, 6, t);
  const k = [1, 2, 5][Math.min(2, Math.floor(t * 3))];
  const wide = 0.75;
  const L = under(pen, b, FLAT, 0, null, (l) => {
    const s = l.r / wide;
    line(g, sample((x) => Math.min(1e6, M ** k * FLAT.f(x / M)), -wide, wide, 200).map(([x, y]) => [l.x + s * x, l.y - s * y]), INK, small ? 2.4 : 3.6);
    dot(g, l.x, l.y, small ? 5 : 7, RED);
  }, wide / M);
  const up = `${M ** k < 1e6 ? times(M ** k) : `${times(Math.round(M ** k / 1e6))} million`} × up`;
  g.font = `600 ${size}px ${FACE}`;
  const at = Math.min(L.x + L.r * 0.8, pen.o.w - 10 - g.measureText(up).width);
  word(g, `${times(M)} × across`, at, L.y - L.r * 0.86, size, INK, "left", 600);
  word(g, up, at, L.y - L.r * 0.86 + size * 1.25, size, INK, "left", 600);
};
