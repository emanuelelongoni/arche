// The subject of analysis: roofs on a line, then roofs on every slope, and one number that says how much lower the next ones are.
// The construction is the same in all pictures. The reader sets the number, and every picture is computed from it.
import { clamp, ease, hint, mix, past, seg, still, used } from "./engine.js";

const BACK = "#24323B";
const INK = "#F3F1E7";
const KEY = "#FFB45C";
const DIM = "#8FA3AD";
const FACE = "Literata, serif";
const TAU = 2 * Math.PI;
/** One colour for the roofs of each step. */
const LAYER = ["#F6B26B", "#EF8A62", "#DE6379", "#B65497", "#8557A8", "#5F66B5", "#4A82C3", "#4BA3C7", "#6BC1C4", "#9ADBC4", "#CDEFD0"];
/** As many steps as a screen can show. */
const DEEP = 10;
const N = 2 ** DEEP;
export const HALF_ROOT = Math.SQRT1_2;

// ── The construction ─────────────────────────────────────────────────────────────────────────
/** The first roof, repeated over each unit: twice the distance to the nearest whole number. */
export const roof = (x) => 2 * Math.abs(x - Math.round(x));
/** The heights after n steps, over one x. */
export const height = (k, x, n = 60) => {
  let y = 0;
  let a = 1;
  for (let i = 0; i < n && a > 1e-15; i++) {
    y += a * roof(x);
    x = (2 * x) % 1;
    a *= k;
  }
  return y;
};
/** The slope of the piece number j after n steps. */
export const slope = (k, n, j) => {
  let m = 0;
  for (let i = 0; i < n; i++) m += (j >> (n - 1 - i)) & 1 ? -2 * (2 * k) ** i : 2 * (2 * k) ** i;
  return m;
};
/** The roofs that a curve is made of: how far each middle lies above the mean of the two ends. */
export const roofsOf = (h) => [...Array(DEEP).keys()].map((n) => {
  const u = N >> n;
  return Float64Array.from({ length: 1 << n }, (_, j) => h[j * u + u / 2] - (h[j * u] + h[(j + 1) * u]) / 2);
});
/** The curve after n steps with given roofs, at all places k/1024; n need not be whole, and then the last roofs are still rising. */
export const built = (roofs, n) => {
  const y = new Float64Array(N + 1);
  for (let i = 0; i < Math.min(DEEP, Math.ceil(n)); i++) {
    const part = ease(clamp(n - i));
    const u = N >> i;
    for (let j = 0; j <= N; j++) if (j % u) y[j] += part * roofs[i][Math.floor(j / u)] * roof(j / u);
  }
  return y;
};
const regular = (k) => [...Array(DEEP).keys()].map((n) => new Float64Array(1 << n).fill(k ** n));
/** The step of the page: two copies of a curve, half as wide and k times as high, on the first roof. */
export const stepped = (h, k) => Float64Array.from({ length: N + 1 }, (_, j) => roof(j / N) + k * h[(2 * j) % N]);
/** The first m waves of the parabola 4x(1−x). */
export const waves = (x, m) => {
  let y = 0;
  for (let i = 0; i < m; i++) y += Math.sin((2 * i + 1) * Math.PI * x) / (2 * i + 1) ** 3;
  return (32 / Math.PI ** 3) * y;
};
export const abel = (x, m) => {
  let y = 0;
  for (let i = 1; i <= m; i++) y += ((i % 2 ? 1 : -1) * Math.sin(i * x)) / i;
  return y;
};
/** By how much the slope changes at the middle when all steps are done, for k below a half. */
export const corner = (k) => -4 + (8 * k) / (1 - 2 * k);

// ── Writing ──────────────────────────────────────────────────────────────────────────────────
const num = (x, n = 2) => {
  const t = x.toFixed(n);
  return (Number(t) === 0 ? (0).toFixed(n) : t).replace("-", "−");
};
/** The number of the page as one reads it: the four that have a name are exact. */
const ratio = (k) => (Math.abs(k - HALF_ROOT) < 1e-9 ? "0.707…" : Math.abs(k - 1 / 3) < 1e-9 ? "⅓" : k === 0.25 ? "¼" : k === 0.5 ? "½" : k === 1 ? "1" : k === 0 ? "0" : num(k));
const label = (g, text, x, y, px, colour = INK, weight = 400, align = "center", room = Infinity) => {
  g.font = `${weight} ${px}px ${FACE}`;
  const wide = g.measureText(text).width;
  if (wide > room) g.font = `${weight} ${(px * room) / wide}px ${FACE}`;
  g.textAlign = align;
  g.textBaseline = "alphabetic";
  g.fillStyle = colour;
  g.fillText(text, x, y);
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
const dot = (g, x, y, r, colour) => {
  g.beginPath();
  g.arc(x, y, r, 0, TAU);
  g.fillStyle = colour;
  g.fill();
};
const faded = (g, alpha, f) => {
  if (alpha <= 0.01) return;
  g.save();
  g.globalAlpha *= Math.min(1, alpha);
  f();
  g.restore();
};
/** A place for a curve: from 0 to 1 across, and from lo to hi upwards. */
const frame = (b, lo, hi, most = 0.8) => {
  const unit = Math.min(b.h / (hi - lo), b.w * most);
  const zero = b.y + b.h + lo * unit;
  return { X: (x) => b.x + b.w * x, Y: (y) => zero - y * unit, unit, zero, b };
};
const every = (y, f, step = 1) => {
  const out = [];
  for (let j = 0; j <= N; j += step) out.push([f.X(j / N), f.Y(y[j])]);
  return out;
};
const ground = (g, f) => line(g, [[f.X(0), f.Y(0)], [f.X(1), f.Y(0)]], DIM, 1.2);
/** The roofs of all steps, each in its colour, the last ones behind. */
const strata = (g, f, k, n, top = true) => {
  const all = regular(k);
  const whole = Math.min(DEEP, Math.ceil(n));
  for (let i = whole; i >= 1; i--) {
    const y = built(all, Math.min(i, n));
    // What the steps so far have made needs no more points than it has corners.
    const p = every(y, f, N >> Math.min(DEEP, i));
    g.beginPath();
    p.forEach((q, j) => (j ? g.lineTo(q[0], q[1]) : g.moveTo(q[0], q[1])));
    g.closePath();
    g.fillStyle = LAYER[i - 1];
    g.fill();
    if (i === whole && top) line(g, p, INK, 1.6);
  }
  ground(g, f);
};
/** The greatest height that is drawn, so that everything has room. */
const summit = (k, n = DEEP) => {
  const y = built(regular(k), n);
  let m = 1;
  for (let j = 0; j <= N; j += 1) m = Math.max(m, y[j]);
  return m;
};

/** As many steps as the lens adds up. For r near 1 they are not the end. */
const FAR = 50;
/** The greatest height after so many steps. For r above a half it is over a third, which is none of the places k/1024. */
const peak = (k) => {
  let m = Math.max(1, height(k, 1 / 3, FAR));
  for (let j = 0; j <= N; j++) m = Math.max(m, height(k, j / N, FAR));
  return m;
};

const HILL = Float64Array.from({ length: N + 1 }, (_, j) => {
  const x = j / N;
  return 1.1 * Math.sin(Math.PI * x) * Math.sin(2.6 * Math.PI * x + 0.5) + 0.35 * Math.sin(3 * Math.PI * x);
});
HILL[0] = HILL[N] = 0;

export default {
  setup() {
    const o = this;
    Object.assign(o, {
      goal: 0.25, k: 0.25, steps: 1, n: 1, ends: 1, slopes: 1, x: 0.3, many: 1, shown: 1, near: 0, zoom: 0,
      mine: new Float64Array(N + 1), from: null, t0: -1e9, seat: 0, bar: null, plot: null,
    });
    let seed = 1948;
    const chance = () => {
      seed = (seed + 0x6d2b79f5) | 0;
      let t = Math.imul(seed ^ (seed >>> 15), 1 | seed);
      t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
      return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
    };
    const normal = () => Math.sqrt(-2 * Math.log(1 - chance())) * Math.cos(TAU * chance());
    o.throw = () => ({ roofs: [...Array(DEEP).keys()].map((n) => Float64Array.from({ length: 1 << n }, () => 0.5 * HALF_ROOT ** n * normal())), at: performance.now() });
    o.paths = [o.throw()];

    o.set = (k) => (o.goal = clamp(k));
    const NAMED = { quarter: 0.25, half: 0.5, root: HALF_ROOT, one: 1, third: 1 / 3, tenth: 0.1 };
    const act = {
      more: () => (o.steps = Math.min(DEEP, o.steps + 1)),
      bare: () => (o.steps = 1),
      sine: () => (o.many = Math.min(12, o.many + 1)),
      calm: () => (o.many = 1),
      near: () => (o.near = Math.min(9, o.near + 1.5)),
      far: () => (o.near = 0),
      hill: () => o.take(HILL),
      flat: () => o.take(new Float64Array(N + 1)),
      step: () => o.go(),
      throw: () => (o.paths = [o.throw()]),
      many: () => (o.paths = [...Array(14)].map(() => o.throw())),
    };
    /** Another curve in the place of the one that is there. */
    o.take = (y, moved = true) => {
      Object.assign(o, { from: moved ? o.mine : null, mine: Float64Array.from(y), t0: performance.now(), n0: performance.now() });
    };
    o.go = () => {
      o.take(stepped(o.mine, o.goal));
    };
    o.el.addEventListener("click", (e) => {
      const key = e.target.closest?.("[data-do]")?.dataset.do;
      if (key in NAMED) {
        o.set(NAMED[key]);
        used.analysis = true;
      }
      act[key]?.();
    });

    const at = (e) => {
      const b = o.cv.getBoundingClientRect();
      return [e.clientX - b.left, e.clientY - b.top];
    };
    const onBar = (q) => o.bar && q[1] > o.bar.y - 6 && q[1] < o.bar.y + o.bar.h + 10 && q[0] > o.bar.x - 14 && q[0] < o.bar.x + o.bar.w + 14;
    const onPlot = (q) => o.plot && q[1] > o.plot.b.y - 10 && q[1] < o.plot.b.y + o.plot.b.h + 10 && q[0] > o.plot.b.x - 40 && q[0] < o.plot.b.x + o.plot.b.w + 40;
    const pull = (q) => {
      const k = Math.round(clamp((q[0] - o.bar.x) / o.bar.w) * 100) / 100;
      // The numbers with a name hold the finger for a moment.
      o.set([0.25, 0.5, HALF_ROOT, 1].find((n) => Math.abs(n - k) < 0.013) ?? k);
      used.analysis = true;
    };
    // Under the lens the window follows the point, so a pull is measured in the window as it was when it began.
    const across = (q) => (o.held === "point" && o.window ? o.window(q[0]) : clamp((q[0] - o.plot.b.x) / o.plot.b.w));
    const drawTo = (q) => {
      const f = o.plot;
      const j = Math.round(across(q) * N);
      const y = clamp((f.zero - q[1]) / f.unit, f.lo, f.hi);
      const [i, z] = o.pen ?? [j, y];
      for (let t = Math.min(i, j); t <= Math.max(i, j); t++) o.mine[t] = i === j ? y : mix(z, y, (t - i) / (j - i));
      o.pen = [j, y];
      o.range = [Math.min(o.range?.[0] ?? j, j), Math.max(o.range?.[1] ?? j, j)];
    };
    /** What was not drawn is a straight line, and both ends are at the height 0. */
    const finish = () => {
      if (!o.range) return;
      let [a, b] = o.range;
      a = Math.max(1, a);
      b = Math.min(N - 1, b);
      for (let t = 0; t < a; t++) o.mine[t] = (o.mine[a] * t) / a;
      for (let t = b + 1; t <= N; t++) o.mine[t] = (o.mine[b] * (N - t)) / (N - b);
      o.n0 = performance.now();
      o.pen = o.range = null;
      used.draw = true;
    };
    const place = () => Math.round(o.p);
    o.cv.addEventListener("pointerdown", (e) => {
      const q = at(e);
      const what = onBar(q) ? "bar" : !onPlot(q) ? "" : place() === 6 ? "draw" : place() === 2 || place() === 5 ? "point" : "";
      if (!what) return undefined;
      o.held = what;
      if (what === "bar") pull(q);
      if (what === "point") {
        o.window = o.plot.across;
        o.x = across(q);
      }
      if (what === "draw") {
        o.take(new Float64Array(N + 1), false);
        drawTo(q);
      }
      o.cv.setPointerCapture(e.pointerId);
      return e.preventDefault();
    });
    o.cv.addEventListener("pointermove", (e) => {
      const q = at(e);
      if (!o.held) {
        o.cv.style.cursor = onBar(q) ? "ew-resize" : onPlot(q) && place() === 6 ? "crosshair" : onPlot(q) && (place() === 2 || (place() === 5 && !o.middle)) ? "ew-resize" : "";
        return;
      }
      // What was held can have left the picture while the page was scrolled.
      if (!(o.held === "bar" ? o.bar : o.plot)) return;
      if (o.held === "bar") pull(q);
      if (o.held === "draw") drawTo(q);
      if (o.held === "point") {
        o.x = across(q);
        used.point = true;
      }
    });
    const end = () => {
      if (o.held === "draw") finish();
      o.held = null;
    };
    o.end = end;
    o.cv.addEventListener("pointerup", end);
    o.cv.addEventListener("pointercancel", end);
    o.cv.addEventListener("touchstart", (e) => o.held && e.preventDefault(), { passive: false });
  },

  draw(p) {
    const o = this;
    const g = o.cv.getContext("2d");
    const ms = performance.now();
    const dt = Math.min(0.1, (ms - (o.ms ?? ms)) / 1000);
    o.ms = ms;
    // A section that speaks of one number begins with it. After that the number is the reader's.
    const seat = Math.round(p);
    if (seat !== o.seat) {
      o.seat = seat;
      o.end();
      o.since = ms;
      const k = { 1: 0.25, 2: 0.25, 3: 0.25, 4: 0.5, 5: 0.5, 6: 0.5 }[seat];
      if (k !== undefined) o.set(k);
      o.near = 0;
    }
    const follow = (x, y, v = 9) => (still || Math.abs(x - y) < 0.0005 ? y : mix(x, y, 1 - Math.exp(-dt * v)));
    o.k = follow(o.k, o.goal, 7);
    o.n = follow(o.n, o.steps, 5);
    o.shown = follow(o.shown, o.many, 5);
    o.zoom = follow(o.zoom, o.near, 3);
    o.high = follow(o.high ?? 1, summit(o.goal), 6);
    if (o.goal !== o.peakOf) Object.assign(o, { peakOf: o.goal, peak: peak(o.goal) });
    o.tall = follow(o.tall ?? 1, o.peak, 6);

    g.setTransform(o.d, 0, 0, o.d, 0, 0);
    g.fillStyle = BACK;
    g.fillRect(0, 0, o.w, o.h);
    const bar = o.narrow ? 46 : 58;
    const { x, y, w, h } = o.r;
    const top = o.narrow ? 0 : 56;
    const box = { x, y: y + top, w, h: h - bar - top - (o.narrow ? 14 : 30) };
    const on = (a) => clamp(1 - 2.2 * Math.abs(a - p));
    const pen = { g, o, p, ms, narrow: o.narrow, px: o.narrow ? 14 : 18 };
    o.plot = null;
    if (!o.narrow) faded(g, Math.min(seg(p, 0.5, 1), 1 - seg(p, 7.4, 7.9)), () => timeline(pen, x, y + 4, w));
    faded(g, on(0), () => first(pen, box));
    faded(g, on(1), () => area(pen, box));
    faded(g, on(2), () => stairs(pen, box));
    faded(g, on(3), () => sines(pen, box));
    faded(g, on(4), () => trust(pen, box));
    faded(g, on(5), () => lens(pen, box));
    faded(g, on(6), () => point(pen, box));
    faded(g, on(7), () => chance(pen, box));
    faded(g, on(8), () => gauges(pen, box));
    faded(g, seg(p, 8.55, 9), () => family(pen, box));
    // Waves and chance have a number of their own, which cannot be set.
    const fixed = Math.max(on(3), on(7), p > 3.4 && p < 4.6 ? on(4) * (1 - seg(past(o, "strip"), -60, 40)) : 0);
    faded(g, 1 - fixed, () => knob(pen, x, y + h - bar, w, bar));
    if (fixed > 0.5) o.bar = null;
    if (p < 0.4) hint(g, "analysis", "Pull at the number", x + w / 2, y + h - bar - 4, 1 - p * 2.5, INK, `600 ${o.narrow ? 14 : 16}px ${FACE}`);
  },
};

// ── The one number ───────────────────────────────────────────────────────────────────────────
const MARKS = [[0.25, "¼"], [0.5, "½"], [HALF_ROOT, "0.707"], [1, "1"]];
const knob = ({ g, o, narrow }, x, y, w, h) => {
  const side = narrow ? 82 : 128;
  const b = { x: x + side, y, w: w - side - 12, h };
  o.bar = b;
  const base = y + h * 0.42;
  label(g, `r = ${ratio(o.goal)}`, x, base + 7, narrow ? 17 : 23, KEY, 600, "left", side - 14);
  line(g, [[b.x, base], [b.x + b.w, base]], DIM, 3);
  line(g, [[b.x, base], [b.x + b.w * o.k, base]], KEY, 5);
  MARKS.forEach(([k, t]) => {
    line(g, [[b.x + b.w * k, base - 8], [b.x + b.w * k, base + 8]], INK, 1.5);
    label(g, t, b.x + b.w * k, base + (narrow ? 25 : 30), narrow ? 13 : 16, INK);
  });
  dot(g, b.x + b.w * o.k, base, narrow ? 10 : 11, KEY);
};

// ── The years, drawn to scale ────────────────────────────────────────────────────────────────
const YEARS = [-250, 1684, 1822, 1826, 1872, 1922, 1948];
const timeline = ({ g, p }, x, y, w) => {
  const at = (year) => x + 14 + ((w - 28) * (year + 250)) / (1948 + 250);
  line(g, [[at(-250), y], [at(1948), y]], INK, 1.3);
  YEARS.forEach((year) => dot(g, at(year), y, 3, INK));
  const k = clamp(p - 1, 0, 6);
  const i = Math.floor(k);
  const now = mix(YEARS[i], YEARS[Math.min(6, i + 1)], ease(k - i));
  dot(g, at(now), y, 8, KEY);
  const n = Math.round(now);
  label(g, n < 0 ? `about ${-n} BC` : String(n), clamp(at(now), x + 60, x + w - 26), y + 32, 21, KEY, 600);
};

// ── Roofs on a line ──────────────────────────────────────────────────────────────────────────
const first = ({ g, o, px }, b) => {
  const f = frame({ ...b, y: b.y + px * 2, h: b.h - px * 2 - 8 }, 0, o.high);
  strata(g, f, o.k, o.n);
  label(g, `${o.steps} step${o.steps > 1 ? "s" : ""}, ${2 ** o.steps - 1} roof${o.steps > 1 ? "s" : ""}`, b.x, b.y + px, px, INK, 400, "left");
};

// ── The area, and what is missing ────────────────────────────────────────────────────────────
const area = ({ g, o, p, ms, narrow, px }, b) => {
  const third = p > 1.55 ? 1 : seg(past(o, "third"), -80, 80);
  const foot = (narrow ? 46 : 96) * third;
  const run = (ms - (o.since ?? ms)) / 1400;
  // Beside the bar the steps begin again and again, while the missing part can still be seen.
  const n = third > 0.5 ? (still ? 2 : 1 + (Math.floor(run / 1.4) % 3)) : still ? 5 : 1 + Math.min(5, Math.max(0, run - 0.4));
  const own = Math.abs(o.goal - 0.25) < 1e-9;
  const f = frame({ ...b, y: b.y + px * 1.8, h: b.h - px * 1.8 - foot - 6 }, 0, o.high);
  strata(g, f, o.k, n, false);
  const curve = [...Array(121).keys()].map((i) => [f.X(i / 120), f.Y(4 * (i / 120) * (1 - i / 120))]);
  line(g, curve, INK, 2.2);
  label(g, own ? "The parabola 4x(1 − x)" : "The parabola needs r = ¼", b.x, b.y + px, px, own ? INK : KEY, 400, "left", b.w);
  faded(g, third, () => {
    // One bar as long as four thirds. Each term is a part of it, and a third of the last one is what is missing.
    const y = b.y + b.h - foot + (narrow ? 18 : 30);
    const t = narrow ? 14 : 26;
    const u = (b.w * 3) / 4;
    const s = Math.max(1, Math.floor(n + 0.001));
    let x = b.x;
    for (let i = 0; i < s; i++) {
      g.fillStyle = LAYER[i];
      g.fillRect(x, y, u / 4 ** i, t);
      if (i < (narrow ? 2 : 3)) label(g, ["1", "¼", "¹⁄₁₆"][i], x + u / 4 ** i / 2, y + t - (narrow ? 2 : 7), narrow ? 13 : 18, "#1B252B", 600);
      x += u / 4 ** i;
    }
    g.fillStyle = INK;
    g.fillRect(x, y, b.x + b.w - x, t);
    line(g, [[b.x, y - 5], [b.x, y + t + 5]], INK, 1.2);
    line(g, [[b.x + b.w, y - 5], [b.x + b.w, y + t + 5]], INK, 1.2);
    label(g, `With r = ¼, white: a third of the last term, 1/${3 * 4 ** (s - 1)}`, b.x + b.w, y + t + (narrow ? 14 : 26), narrow ? 13 : 17, INK, 400, "right", b.w);
  });
};

// ── The staircase of slopes ──────────────────────────────────────────────────────────────────
const stairs = ({ g, o, p, ms, narrow, px }, b) => {
  const back = p > 2.55 ? 1 : seg(past(o, "back"), -80, 80);
  const n = still ? 7 : 1 + Math.min(6, Math.max(0, Math.floor((ms - (o.since ?? ms)) / 1500)));
  const up = { ...b, y: b.y + px * 1.6, h: b.h * 0.5 - px * 1.8 };
  const f = frame(up, 0, o.high);
  strata(g, f, o.k, n);
  const low = { x: b.x, y: b.y + b.h * 0.56, w: b.w, h: b.h * 0.42 };
  const steep = Array.from({ length: 2 ** n }, (_, j) => slope(o.k, n, j));
  const most = Math.max(4, ...steep);
  const Y = (m) => low.y + low.h / 2 - (m / most) * low.h * 0.48;
  const X = (x) => low.x + low.w * x;
  const j = Math.min(2 ** n - 1, Math.floor(o.x * 2 ** n));
  o.plot = { ...f, b: { ...b } };
  faded(g, back, () => {
    // The area from the left end to the point.
    for (let i = 0; i <= j; i++) {
      const [u, v] = [i / 2 ** n, i === j ? o.x : (i + 1) / 2 ** n];
      g.fillStyle = steep[i] >= 0 ? "rgba(255,180,92,.5)" : "rgba(75,163,199,.55)";
      g.fillRect(X(u), Math.min(Y(0), Y(steep[i])), X(v) - X(u), Math.abs(Y(steep[i]) - Y(0)));
    }
  });
  line(g, [[X(0), Y(0)], [X(1), Y(0)]], DIM, 1.2);
  if (Math.abs(o.goal - 0.25) < 1e-9) line(g, [[X(0), Y(4)], [X(1), Y(-4)]], KEY, 2, [6, 6]);
  steep.forEach((m, i) => line(g, [[X(i / 2 ** n), Y(m)], [X((i + 1) / 2 ** n), Y(m)]], i === j ? KEY : INK, i === j ? 5 : 2.5));
  const y = height(o.k, o.x, n);
  line(g, [[X(o.x), f.Y(y)], [X(o.x), Y(steep[j])]], KEY, 1.2, [3, 5]);
  dot(g, X(o.x), f.Y(y), narrow ? 7 : 8, KEY);
  dot(g, X(o.x), Y(steep[j]), narrow ? 5 : 6, KEY);
  label(g, back > 0.5 ? `Height over x: ${num(y)}, area: ${num(y)}` : `${n} steps`, b.x, b.y + px * 0.9, px, INK, 400, "left", b.w);
  // Only numbers that belong to what is drawn: while r moves, the slope belongs to the r of the picture.
  label(g, `Slope of the marked piece: ${num(steep[j])}`, low.x + low.w, low.y - 2, px, KEY, 600, "right", b.w);
  if (back > 0.5) hint(g, "point", "Pull the point", X(clamp(o.x, 0.16, 0.84)), Y(0) + (steep[j] > 0 ? 24 : -12), back, INK, `600 ${narrow ? 14 : 16}px ${FACE}`);
};

// ── The parabola made of waves ───────────────────────────────────────────────────────────────
const sines = ({ g, o, narrow, px }, b) => {
  const f = frame({ ...b, y: b.y + px * 1.8, h: b.h * 0.6 - px * 1.8 }, 0, 1.06);
  const m = Math.floor(o.shown + 0.001);
  const part = o.shown - m;
  const at = (x) => mix(waves(x, m), waves(x, m + 1), part);
  const list = [...Array(241).keys()].map((i) => i / 240);
  g.beginPath();
  list.forEach((x, i) => (i ? g.lineTo(f.X(x), f.Y(4 * x * (1 - x))) : g.moveTo(f.X(0), f.Y(0))));
  g.closePath();
  g.fillStyle = "#3A4B55";
  g.fill();
  ground(g, f);
  line(g, list.map((x) => [f.X(x), f.Y(at(x))]), KEY, 3);
  label(g, `${o.many} wave${o.many > 1 ? "s" : ""}: in the middle ${num(waves(0.5, o.many), 4)}`, b.x, b.y + px, px, INK, 400, "left", b.w);
  // The waves one by one, each enlarged as its number says.
  const rows = Math.min(o.many, narrow ? 3 : 4);
  const low = { y: b.y + b.h * 0.67, h: b.h * 0.33 };
  for (let i = 0; i < rows; i++) {
    const n = 2 * i + 1;
    const y = low.y + ((i + 0.5) * low.h) / (narrow ? 3 : 4);
    const a = (low.h / (narrow ? 3 : 4)) * 0.36;
    line(g, list.map((x) => [b.x + b.w * 0.76 * x, y - a * Math.sin(n * Math.PI * x)]), LAYER[i], 2.2);
    label(g, n === 1 ? "share 1" : `share 1/${n ** 3}`, b.x + b.w, y + 6, narrow ? 14 : 17, LAYER[i], 600, "right");
  }
};

// ── Close at each place, and close everywhere at once ────────────────────────────────────────
const trust = ({ g, o, p, ms, narrow, px }, b) => {
  const strip = p > 4.5 ? 1 : seg(past(o, "strip"), -60, 40);
  faded(g, 1 - strip, () => {
    const T = still ? 12 : 1 + (((ms - (o.since ?? ms)) / 420) % 40);
    const m = Math.floor(T);
    const X = (x) => b.x + (b.w * (x + 1.6)) / (3 * Math.PI + 0.2);
    const mid = b.y + b.h * 0.54;
    const u = b.h * 0.2;
    line(g, [[X(-1.6), mid], [X(3 * Math.PI - 1.4), mid]], DIM, 1.2);
    // The end: straight pieces, and one point at each jump.
    line(g, [[X(-1.6), mid + 0.8 * u], [X(Math.PI), mid - (Math.PI / 2) * u]], INK, 5);
    line(g, [[X(Math.PI), mid + (Math.PI / 2) * u], [X(3 * Math.PI - 1.4), mid - ((Math.PI - 1.4) / 2) * u]], INK, 5);
    [-1, 1].forEach((s) => dot(g, X(Math.PI), mid + (s * Math.PI * u) / 2, 6, BACK));
    [-1, 1].forEach((s) => {
      g.beginPath();
      g.arc(X(Math.PI), mid + (s * Math.PI * u) / 2, 6, 0, TAU);
      g.strokeStyle = INK;
      g.lineWidth = 2;
      g.stroke();
    });
    dot(g, X(Math.PI), mid, 5, INK);
    line(g, [...Array(601).keys()].map((i) => {
      const x = -1.6 + (i / 600) * (3 * Math.PI + 0.2);
      return [X(x), mid - abel(x, m) * u];
    }), KEY, 2);
    label(g, "0", X(0), mid + px * 1.5, px, INK);
    label(g, "π", X(Math.PI) + 14, mid + px * 1.5, px, INK);
    label(g, "2π", X(2 * Math.PI), mid + px * 1.5, px, INK);
    label(g, `Abel’s sum, ${m} wave${m > 1 ? "s" : ""}`, b.x, b.y + px, px, KEY, 600, "left", b.w);
  });
  faded(g, strip, () => {
    const n = still ? 4 : 1 + Math.floor(((ms - (o.since ?? ms)) / 1700) % 7);
    const k = o.k;
    const tall = k < 0.9999 ? k ** n / (1 - k) : Infinity;
    const f = frame({ ...b, y: b.y + px * 2, h: b.h - px * 2 - 6 }, 0, Math.max(o.high, Math.min(summit(k, 1) + 1 / (1 - Math.min(k, 0.72)), 3.6)));
    g.save();
    g.beginPath();
    g.rect(b.x - 2, f.b.y - 4, b.w + 4, f.b.h + 8);
    g.clip();
    const base = every(built(regular(k), n), f, N >> n);
    const lift = Math.min(tall, 50) * f.unit;
    g.beginPath();
    base.forEach((q, i) => (i ? g.lineTo(q[0], q[1]) : g.moveTo(q[0], q[1])));
    [...base].reverse().forEach((q) => g.lineTo(q[0], q[1] - lift));
    g.closePath();
    g.fillStyle = "rgba(75,163,199,.42)";
    g.fill();
    line(g, base, LAYER[7], 2);
    if (k < 0.9999) line(g, every(built(regular(k), DEEP), f), INK, 2);
    g.restore();
    ground(g, f);
    const settled = o.k === o.goal;
    label(g, o.goal === 1 ? `${n} step${n > 1 ? "s" : ""}. Over ⅓ the height is ${num((2 * n) / 3)}` : `${n} step${n > 1 ? "s" : ""}. Height of the strip: ${settled ? num(tall, 3) : "…"}`, b.x, b.y + px, px, INK, 400, "left", b.w);
    if (k > 0.9999) {
      const h = height(1, 1 / 3, n);
      line(g, [[f.X(1 / 3), f.Y(0)], [f.X(1 / 3), Math.max(f.b.y, f.Y(h))]], KEY, 2, [3, 5]);
      if (f.Y(h) > f.b.y) dot(g, f.X(1 / 3), f.Y(h), 7, KEY);
    }
  });
};

// ── Nearer to one point ──────────────────────────────────────────────────────────────────────
const lens = ({ g, o, p, ms, narrow, px }, b) => {
  const mid = p > 5.55 || past(o, "corners") > 0;
  if (mid !== o.middle) {
    o.middle = mid;
    if (p > 4.6 && p < 5.55) {
      o.near = mid ? 4 : 0;
      o.set(mid ? 1 / 3 : 0.5);
    }
  }
  const c = mid ? 0.5 : o.x;
  const up = { x: b.x, y: b.y + px * 1.7, w: b.w, h: b.h * (mid ? 0.74 : 0.56) - px * 1.7 };
  const scale = 2 ** o.zoom;
  const h0 = height(o.k, c, FAR);
  const far = frame(up, 0, o.tall);
  // From the whole to a window about the point, equally enlarged in both directions.
  const t = clamp(o.zoom / 1.5);
  const cx = mix(0.5, c, t);
  const cy = mix(o.tall / 2, h0, t);
  const X = (x) => up.x + up.w * (0.5 + (x - cx) * scale);
  const across = up.w;
  const unit = mix(far.unit, across, t) * scale;
  const Y = (y) => up.y + up.h * 0.5 - (y - cy) * unit;
  g.save();
  g.beginPath();
  g.rect(up.x, up.y, up.w, up.h);
  g.clip();
  g.fillStyle = "#2D3E48";
  g.fillRect(up.x, up.y, up.w, up.h);
  const ends = o.goal < 1 && o.k < 0.9999;
  let points = 0;
  if (ends) {
    // Places with the denominator 2^m, where all later roofs are 0, and between them the two at a third, where all later roofs are
    // at two thirds of their height. So the drawing meets the peaks as well as the valleys.
    const m = 2 ** Math.ceil(Math.log2((up.w * scale) / 3));
    const q = [];
    for (let j = Math.max(0, Math.floor((cx - 0.5 / scale) * m)); j <= Math.min(m, Math.ceil((cx + 0.5 / scale) * m)); j++)
      for (const x of [j / m, (j + 1 / 3) / m, (j + 2 / 3) / m]) if (x <= 1) q.push([X(x), Y(height(o.k, x, FAR))]);
    points = Math.round(q.length / 100) * 100;
    // The point itself belongs to the curve, although no such place may meet it.
    q.push([X(c), Y(h0)]);
    q.sort((s, u) => s[0] - u[0]);
    line(g, q, INK, 2.2);
    dot(g, X(c), Y(h0), 7, KEY);
  }
  g.restore();
  o.plot = mid ? null : { b: { ...b }, across: (sx) => clamp(cx + ((sx - up.x) / up.w - 0.5) / scale) };
  // What the first steps leave out is less than a third of a pixel, or it is said.
  const whole = (o.k ** FAR / (1 - o.k)) * unit < 0.3;
  const z = Math.round(scale * 10) / 10;
  label(g, !ends ? "There is no curve at the end" : `${whole ? "The finished curve" : `The first ${FAR} steps`}${o.zoom < 0.05 ? "" : `, enlarged ${scale < 10 ? z : Math.round(scale)} times`}, drawn through about ${points} points`, b.x, b.y + px * 0.9, px, INK, 400, "left", b.w);
  const low = { x: b.x, y: up.y + up.h + px * 0.6, w: b.w, h: b.y + b.h - up.y - up.h - px * 0.6 };
  if (mid) {
    const k = o.goal;
    const settled = o.k === o.goal;
    const y = low.y + px * 1.4;
    if (k >= 0.5) {
      label(g, k < 1 ? "The slopes do not settle, here or anywhere" : "There is no curve at the end", low.x + low.w / 2, y, px * 1.1, KEY, 600, "center", low.w);
      return;
    }
    const turn = corner(k);
    label(g, settled ? `slope ${num(-turn / 2)}` : "", low.x, y, px * 1.1, INK, 400, "left");
    label(g, settled ? `slope ${num(turn / 2)}` : "", low.x + low.w, y, px * 1.1, INK, 400, "right");
    label(g, !settled ? "" : k === 0.25 ? "No corner: 0" : `The corner: ${num(turn)}`, low.x + low.w / 2, y + px * 1.7, px * 1.2, KEY, 600, "center", low.w);
    return;
  }
  // The slopes of the chords over the point, one for each step.
  const n = DEEP;
  const list = [...Array(n + 1).keys()].map((i) => slope(o.k, i, Math.min(2 ** i - 1, Math.floor(c * 2 ** i))));
  const most = Math.max(4, ...list.map(Math.abs));
  const at = (i) => [low.x + 8 + ((low.w - 16) * i) / n, low.y + px * 1.5 + (low.h - px * 1.8) * (0.5 - (0.46 * list[i]) / most)];
  label(g, "The slopes of the chords, step by step", low.x, low.y + px * 0.9, px * 0.9, KEY, 400, "left", low.w);
  line(g, [[low.x, low.y + px * 1.5 + (low.h - px * 1.8) / 2], [low.x + low.w, low.y + px * 1.5 + (low.h - px * 1.8) / 2]], DIM, 1);
  line(g, list.map((_, i) => at(i)), LAYER[7], 1.6);
  list.forEach((_, i) => dot(g, ...at(i), narrow ? 4 : 5, KEY));
  if (ends) hint(g, "point", "Pull the point", up.x + up.w / 2, up.y + up.h - 12, 1, INK, `600 ${narrow ? 14 : 16}px ${FACE}`);
};

// ── A curve as one point ─────────────────────────────────────────────────────────────────────
const point = ({ g, o, p, ms, narrow, px }, b) => {
  const hats = p > 6.55 ? 1 : seg(past(o, "hats"), -60, 40);
  // Whoever comes here without a curve finds one to take apart.
  if (hats > 0.5 && !o.hatted) {
    o.hatted = true;
    if (o.mine.every((y) => y === 0)) o.take(HILL);
  }
  const foot = b.h * 0.3 * hats;
  const lo = -1.1;
  const hi = Math.max(1.7, o.high * 1.06);
  const f = { ...frame({ ...b, y: b.y + px * 1.8, h: b.h - px * 1.8 - foot - 4 }, lo, hi, 9), lo, hi };
  o.plot = f;
  const t = o.from ? ease(clamp((ms - o.t0) / (still ? 1 : 900))) : 1;
  const shown = t < 1 ? o.mine.map((y, i) => mix(o.from[i], y, t)) : o.mine;
  ground(g, f);
  const bare = o.mine.every((y) => y === 0) && !o.held;
  faded(g, 1 - hats, () => {
    const goal = built(regular(o.k), DEEP);
    if (o.goal < 1) line(g, every(goal, f), LAYER[7], 1.6, [2, 5]);
    line(g, every(shown, f), KEY, 3);
    // Only at the places k/1024. The roofs of later steps are 0 there, so this can be 0 while the curves still differ in between.
    let far = 0;
    if (t >= 1 && o.k === o.goal) for (let i = 0; i <= N; i++) far = Math.max(far, Math.abs(o.mine[i] - goal[i]));
    label(g, o.goal === 1 ? "With r = 1 nothing comes nearer" : t < 1 || o.k !== o.goal ? "Distance …" : `Greatest gap to the curve that stays, at ${N + 1} places: ${num(far, 3)}`, b.x, b.y + px, px, INK, 400, "left", b.w);
  });
  faded(g, hats, () => {
    const roofs = roofsOf(o.mine);
    const n = o.held ? 0 : still ? DEEP : clamp((ms - Math.max(o.n0 ?? 0, o.since ?? 0)) / 1100, 0, DEEP);
    line(g, every(shown, f), "#5C727E", 5);
    if (t >= 1) line(g, every(built(roofs, n), f), KEY, 2.4);
    label(g, bare ? "No curve yet" : `The first ${Math.ceil(n) || 0} step${Math.ceil(n) === 1 ? "" : "s"} of roofs`, b.x, b.y + px, px, INK, 400, "left", b.w);
    // The coordinates: one stick for each roof, a row for each step.
    const rows = 5;
    const y0 = b.y + b.h - foot + 6;
    const H = foot / rows;
    for (let i = 0; i < rows; i++) {
      const y = y0 + (i + 0.5) * H;
      line(g, [[b.x, y], [b.x + b.w, y]], "#3F525D", 1);
      const most = Math.max(1e-9, ...roofs[i].map(Math.abs));
      const s = (H * 0.44) / Math.max(most, 0.5 ** i);
      if (n >= i + 0.01) roofs[i].forEach((a, j) => line(g, [[b.x + (b.w * (j + 0.5)) / roofs[i].length, y], [b.x + (b.w * (j + 0.5)) / roofs[i].length, y - a * s]], LAYER[i], Math.max(2, 9 - 1.6 * i)));
    }
  });
  if (bare || !used.draw) hint(g, "draw", "Draw a curve here", b.x + b.w / 2, b.y + px * 2.6, 1, INK, `600 ${narrow ? 15 : 19}px ${FACE}`);
};

// ── Chance ───────────────────────────────────────────────────────────────────────────────────
const chance = ({ g, o, ms, px }, b) => {
  const f = frame({ ...b, y: b.y + px * 2, h: b.h - px * 2 }, -1.5, 1.5, 9);
  ground(g, f);
  g.save();
  g.beginPath();
  g.rect(b.x, b.y, b.w, b.h);
  g.clip();
  o.paths.forEach((path, i) => {
    const n = still ? DEEP : clamp((ms - Math.max(path.at, o.since ?? 0)) / 650, 0, DEEP);
    line(g, every(built(path.roofs, n), f), o.paths.length > 1 ? LAYER[i % LAYER.length] : INK, o.paths.length > 1 ? 1.3 : 2);
  });
  g.restore();
  const n = still ? DEEP : Math.ceil(clamp((ms - Math.max(o.paths[0].at, o.since ?? 0)) / 650, 0, DEEP));
  label(g, `${n} step${n === 1 ? "" : "s"}, sizes ½ · 0.707ⁿ for n = 0, 1, 2, …`, b.x, b.y + px, px, INK, 400, "left", b.w);
};

// ── Three comparisons with 1 ─────────────────────────────────────────────────────────────────
const gauges = ({ g, o, narrow, px }, b) => {
  const foot = narrow ? 74 : 128;
  const f = frame({ ...b, y: b.y + px * 1.6, h: b.h - px * 1.6 - foot }, 0, o.high);
  strata(g, f, o.k, DEEP);
  const k = o.goal;
  label(g, k < 1 ? `Area in the end ${o.k === k ? num(1 / (2 * (1 - k)), 3) : "…"} (${DEEP} steps shown)` : `After ${DEEP} steps, and it goes on growing`, b.x, b.y + px * 0.9, px, INK, 400, "left", b.w);
  const rows = [
    ["r", o.k, k < 1 ? "there is a curve" : "no curve"],
    ["2r", 2 * o.k, k < 0.5 ? "the slopes settle" : k < 1 ? "no slope anywhere" : "no curve"],
    ["4r", 4 * o.k, k === 0.25 ? "no corner" : k < 0.5 && k > 0 ? "corners stay" : k === 0 ? "one corner" : k < 1 ? "nothing but bends" : "no curve"],
  ];
  const H = (foot - 12) / 3;
  const left = b.x + (narrow ? 30 : 44);
  const u = (b.w - (narrow ? 180 : 250)) / 4;
  rows.forEach(([name, v, says], i) => {
    const y = b.y + b.h - foot + 16 + (i + 0.5) * H;
    label(g, name, b.x, y + 6, px, INK, 600, "left");
    line(g, [[left, y], [left + 4 * u, y]], "#4B606C", 2);
    line(g, [[left, y], [left + v * u, y]], KEY, narrow ? 6 : 9);
    line(g, [[left + u, y - H * 0.4], [left + u, y + H * 0.4]], INK, 2);
    label(g, says, b.x + b.w, y + 6, narrow ? 14 : 17, INK, 400, "right");
  });
  label(g, "1", left + u, b.y + b.h - foot + 12, narrow ? 12 : 15, INK);
};

// ── The whole family ─────────────────────────────────────────────────────────────────────────
const FAMILY = [0, 0.1, 0.25, 1 / 3, 0.4, 0.5, 0.6, HALF_ROOT];
const family = ({ g, narrow }, b) => {
  const cols = narrow ? 4 : 2;
  const rows = FAMILY.length / cols;
  const [W, H] = [b.w / cols, b.h / rows];
  FAMILY.forEach((k, i) => {
    const c = { x: b.x + (i % cols) * W + W * 0.05, y: b.y + Math.floor(i / cols) * H + 4, w: W * 0.9, h: H - (narrow ? 24 : 34) };
    strata(g, frame(c, 0, 2.45, 0.7), k, 9);
    label(g, k === HALF_ROOT ? "0.707…" : ratio(k), c.x + c.w / 2, c.y + c.h + (narrow ? 15 : 22), narrow ? 13 : 17, KEY, 600);
  });
};
