// Cutting squares: one rectangle after another is cut into squares as large as possible, and each time it tells something else.
import { clamp, ease, hint, mix, past, seg, still, used } from "./engine.js";

const BACK = "#123A32";
const TEXT = "#F7EEDB";
const GOLD = "#F0B94A";
const PAPERS = [GOLD, "#E8674A", TEXT, "#7DC4D4", "#EDA0B4", "#A9C24B"];
const FACE = "Vollkorn, serif";
const tint = (l) => PAPERS[((l % 6) + 6) % 6];

/** The cutting of w by h, as runs of equal squares. The digits may be given where they cannot be trusted to rounding. */
const cut = (w, h, { digits = null, levels = 40 } = {}) => {
  const runs = [];
  let [x, y] = [0, 0];
  for (let l = 0; l < levels && w > 1e-13 && h > 1e-13; l++) {
    const across = digits ? l % 2 === 0 : w >= h;
    const [long, s] = across ? [w, h] : [h, w];
    const q = digits ? digits[l] : Math.floor(long / s + 1e-9);
    if (!q) break;
    runs.push({ x, y, s, q, across, l });
    if (across) {
      x += q * s;
      w -= q * s;
    } else {
      y += q * s;
      h -= q * s;
    }
  }
  return runs;
};
const divide = (a, b) => (b ? [Math.floor(a / b), ...divide(b, a % b)] : []);

// ── What the sections use ────────────────────────────────────────────────────────────────────
const EUCLID = cut(1071, 462);
const COPRIME = cut(13, 8);
const SHAPE = cut(51, 22);
const PI = cut(Math.PI, 1, { digits: [3, 7, 15, 1, 292], levels: 5 });
/** Where one looks in the rectangle of pi: all of it, then the last of the seven squares, then the last of the fifteen. */
const LOOK = (() => {
  const [, seven, fifteen, one] = PI;
  return [
    { x: 0, y: 0, w: Math.PI, h: 1 },
    { x: 3, y: seven.y + 6 * seven.s, w: seven.s, h: seven.s + fifteen.s },
    { x: one.x - one.s * 0.6, y: fifteen.y, w: one.s * 1.6, h: fifteen.s },
  ];
})();
/** The rectangle of 33 by 32 that Zbigniew Moroń found in 1925. */
const NINE = [[18, 0, 0], [15, 18, 0], [14, 0, 18], [4, 14, 18], [7, 18, 15], [8, 25, 15], [10, 14, 22], [1, 24, 22], [9, 24, 23]];
const PRIMES = [...Array(400).keys()].filter((p) => p % 4 === 1 && p > 5 && ![...Array(20).keys()].some((d) => d > 1 && d < p && p % d === 0));
const middle = (p) => {
  let n = 1;
  while ((n * n + 1) % p) n++;
  const digits = divide(p, n);
  let [a, b] = [p, n];
  for (let i = 0; i < digits.length / 2; i++) [a, b] = [b, a % b];
  return { p, n, digits, runs: cut(p, n), rest: [a, b] };
};
/** Shapes that come back after two runs of cuts, `size` times smaller; `unit` is the factor of one return. */
const SHAPES = {
  golden: { x: (1 + Math.sqrt(5)) / 2, digits: [1, 1], size: (3 + Math.sqrt(5)) / 2, unit: (1 + Math.sqrt(5)) / 2 },
  silver: { x: 1 + Math.SQRT2, digits: [2, 2], size: 3 + 2 * Math.SQRT2, unit: 1 + Math.SQRT2 },
  mixed: { x: (1 + Math.sqrt(3)) / 2, digits: [1, 2], size: 2 + Math.sqrt(3), unit: 2 + Math.sqrt(3) },
};

export default {
  setup() {
    const o = this;
    Object.assign(o, { a: 297, b: 210, born: performance.now(), prime: middle(13), primed: 0, shape: "golden", shaped: performance.now(), down: false });
    const act = {
      sheet: () => Object.assign(o, { a: 297, b: 210, born: performance.now() }),
      any: () => Object.assign(o, { a: 120 + Math.floor(Math.random() * 200), b: 60 + Math.floor(Math.random() * 180), born: performance.now() }),
      prime: () => {
        const i = PRIMES.indexOf(o.prime.p);
        Object.assign(o, { prime: middle(PRIMES[(i + 1) % 18]), primed: performance.now() });
      },
    };
    for (const key of Object.keys(SHAPES)) act[key] = () => Object.assign(o, { shape: key, shaped: performance.now() });
    o.el.addEventListener("click", (e) => act[e.target.closest?.("[data-do]")?.dataset.do]?.());

    const at = (e) => {
      const r = o.cv.getBoundingClientRect();
      return [e.clientX - r.left, e.clientY - r.top];
    };
    const near = ([x, y]) => {
      const m = o.sheet;
      if (!m) return false;
      const [u, v] = [m.x + o.a * m.s, m.y + o.b * m.s];
      return Math.hypot(x - u, y - v) < 44 || (x > m.x && x < u + 12 && y > m.y && y < v + 12);
    };
    const move = (e) => {
      const [x, y] = at(e);
      const m = o.sheet;
      if (!o.down || !m) {
        o.cv.style.cursor = near([x, y]) ? "nwse-resize" : "";
        return;
      }
      used.squares = true;
      o.a = Math.round(clamp((x - m.x + o.down[0]) / m.s, 30, m.a));
      o.b = Math.round(clamp((y - m.y + o.down[1]) / m.s, 30, m.b));
      o.born = 0;
    };
    o.cv.addEventListener("pointerdown", (e) => {
      const q = at(e);
      if (!near(q)) return;
      o.down = [o.sheet.x + o.a * o.sheet.s - q[0], o.sheet.y + o.b * o.sheet.s - q[1]];
      o.cv.setPointerCapture(e.pointerId);
    });
    o.cv.addEventListener("pointermove", move);
    for (const kind of ["pointerup", "pointercancel"]) o.cv.addEventListener(kind, () => (o.down = false));
  },

  draw(p) {
    const o = this;
    const g = o.cv.getContext("2d");
    const ms = performance.now();
    g.setTransform(o.d, 0, 0, o.d, 0, 0);
    g.fillStyle = BACK;
    g.fillRect(0, 0, o.w, o.h);
    const { x, y, w, h } = o.r;
    const foot = o.narrow ? 40 : 62;
    const box = { x, y, w, h: h - foot };
    const pen = { g, o, ms, narrow: o.narrow, foot: { x, y: y + h - foot * 0.3, w } };
    const on = (a, b = a) => clamp(1 - 2.4 * Math.max(a - p, p - b, 0));
    const show = (alpha, f) => {
      if (alpha <= 0.01) return;
      g.save();
      g.globalAlpha *= alpha;
      f();
      g.restore();
    };
    o.sheet = null;
    show(Math.max(on(0), on(8)), () => sheet(pen, box));
    show(on(1), () => last(pen, box, seg(past(o, "grid"), -20, 260)));
    const one = seg(past(o, "one"), 30, 150);
    show(on(2) * (1 - one), () => same(pen, box, clamp(past(o, "blocks") / 190)));
    show(on(2) * one, () => {
      const m = fit(box, 13, 8);
      squares(pen, COPRIME, m, { sides: true });
      row(pen, [1, 1, 1, 1, 2]);
    });
    const endless = seg(past(o, "endless"), -40, 100);
    show(on(3) * (1 - endless), () => {
      squares(pen, SHAPE, fit(box, 51, 22));
      row(pen, [2, 3, 7]);
    });
    o.since = past(o, "endless") > 0 ? (o.since ?? ms) : null;
    show(on(3) * endless, () => {
      forever(pen, box, SHAPES.silver, Math.SQRT2, o.since ? (ms - o.since) / 1000 - 3 : 0);
      row(pen, [1, 2, 2, 2, 2, 2, 2], "…");
    });
    show(on(4), () => pie(pen, box, seg(past(o, "seven"), -160, 30) + seg(past(o, "thousand"), 30, 280)));
    show(on(5), () => thirteen(pen, box, seg(past(o, "middle"), -30, 130)));
    const second = seg(past(o, "second"), -20, 160);
    show(on(6) * (1 - second), () => nine(pen, box));
    show(on(6) * second, () => ledger(pen, box));
    show(on(7), () => {
      const s = SHAPES[o.shape];
      const table = seg(past(o, "powers"), -60, 160);
      const upper = { ...box, h: mix(box.h, box.h * 0.46, table) };
      forever(pen, upper, s, s.x, (ms - o.shaped) / 1000 - 2);
      show(table, () => powers(pen, { ...box, y: box.y + box.h * 0.54, h: box.h * 0.46 }, s.unit));
      row(pen, [0, 1, 2, 3, 4, 5, 6].map((i) => s.digits[i % 2]), "…");
    });
  },
};

// ── Drawing ──────────────────────────────────────────────────────────────────────────────────
const fit = (b, w, h) => {
  const s = Math.min(b.w / w, b.h / h);
  return { s, x: b.x + (b.w - w * s) / 2, y: b.y + (b.h - h * s) / 2 };
};
const label = (g, text, x, y, size, colour = TEXT, align = "center", weight = 400) => {
  g.font = `${weight} ${size}px ${FACE}`;
  g.textAlign = align;
  g.textBaseline = "alphabetic";
  g.fillStyle = colour;
  g.fillText(text, x, y);
};
/** The largest size, at most `size`, at which each of the lines fits into the width. */
const within = (g, lines, size, width, weight = 400) => {
  g.font = `${weight} ${size}px ${FACE}`;
  return size * Math.min(1, width / Math.max(...lines.map((t) => g.measureText(t).width)));
};
/** Runs of squares, each a sheet of paper; those too small to be seen one by one are drawn as one strip. */
const squares = ({ g, o }, runs, m, { sides = false, shift = 0, count = Infinity, fade = null } = {}) => {
  let left = count;
  for (const r of runs) {
    const s = r.s * m.s;
    const [X, Y] = [m.x + r.x * m.s, m.y + r.y * m.s];
    if (s < 0.15) continue;
    g.save();
    if (fade) g.globalAlpha *= fade(r.l);
    g.fillStyle = tint(r.l + shift);
    if (s < 3) {
      if (left > 0) g.fillRect(X, Y, r.across ? s * r.q : s, r.across ? s : s * r.q);
      left -= r.q;
    } else {
      const gap = Math.min(1.6, s * 0.03);
      for (let i = 0; i < r.q && left > 0; i++, left--) {
        const [u, v] = r.across ? [X + i * s, Y] : [X, Y + i * s];
        if (u > o.w || v > o.h || u + s < 0 || v + s < 0) continue;
        g.fillStyle = tint(r.l + shift);
        g.fillRect(u + gap / 2, v + gap / 2, s - gap, s - gap);
        if (sides && s > 19) label(g, String(r.s), u + s / 2, v + s / 2 + Math.min(s * 0.26, 34) * 0.34, Math.min(s * 0.4, 34), BACK);
      }
    }
    g.restore();
  }
};
/** The name of the shape, each digit in the colour of its squares. */
const row = ({ g, foot, narrow }, digits, tail = "", lit = null) => {
  let size = narrow ? 23 : 34;
  g.font = `600 ${size}px ${FACE}`;
  let gap = size * 0.55;
  const words = [...digits.map(String), ...(tail ? [tail] : [])];
  let wide = words.reduce((s, d) => s + g.measureText(d).width + gap, -gap);
  // Before an equation all digits have to stand, so the type becomes smaller.
  if (tail.includes("=") && wide > foot.w) {
    size *= foot.w / wide;
    gap = size * 0.55;
    g.font = `600 ${size}px ${FACE}`;
    wide = words.reduce((s, d) => s + g.measureText(d).width + gap, -gap);
  }
  while (!tail.includes("=") && wide > foot.w && words.length > 3) {
    words.splice(words.length - (tail ? 2 : 1), 1);
    wide = words.reduce((s, d) => s + g.measureText(d).width + gap, -gap);
    if (!tail) words[words.length - 1] = "…";
  }
  let x = foot.x + (foot.w - wide) / 2;
  words.forEach((d, i) => {
    label(g, d, x, foot.y, size, d === "…" ? TEXT : tint(lit ? lit(i) : i), "left", 600);
    g.font = `600 ${size}px ${FACE}`;
    x += g.measureText(d).width + gap;
  });
};

const sheet = (pen, box) => {
  const { g, o, ms, narrow } = pen;
  const top = narrow ? 22 : 36;
  const s = Math.min(box.w / 330, (box.h - top) / 262);
  const m = { s, x: box.x + (box.w - 297 * s) / 2 - (narrow ? 0 : 8), y: box.y + top + Math.max(0, (box.h - top - 230 * s) / 2) };
  Object.assign(m, { a: (box.x + box.w - m.x) / s, b: (box.y + box.h - m.y) / s });
  o.sheet = m;
  o.a = Math.min(o.a, Math.floor(m.a));
  o.b = Math.min(o.b, Math.floor(m.b));
  const runs = cut(o.a, o.b);
  const total = runs.reduce((n, r) => n + r.q, 0);
  const count = still || !o.born ? Infinity : Math.floor(((ms - o.born) / 1000) * Math.max(5, total / 2.5));
  g.strokeStyle = TEXT;
  g.lineWidth = 1.5;
  g.strokeRect(m.x, m.y, o.a * s, o.b * s);
  squares(pen, runs, m, { count });
  label(g, `${o.a} × ${o.b}`, m.x, m.y - 10, narrow ? 17 : 22, TEXT, "left");
  const [u, v] = [m.x + o.a * s, m.y + o.b * s];
  g.beginPath();
  g.arc(u, v, narrow ? 9 : 11, 0, 2 * Math.PI);
  g.fillStyle = BACK;
  g.fill();
  g.strokeStyle = TEXT;
  g.lineWidth = 3;
  g.stroke();
  hint(g, "squares", "Drag", u - 18, v + (narrow ? 24 : 32), 1, TEXT, `${narrow ? 15 : 18}px ${FACE}`, "right");
  let n = 0;
  row(pen, runs.filter((r) => (n += r.q) - r.q < count).map((r) => r.q));
};

const last = (pen, box, t) => {
  const { g } = pen;
  const m = fit(box, 1071, 462);
  squares(pen, EUCLID, m, { sides: true });
  if (t > 0) {
    // The grid of the last square grows from its corner.
    g.save();
    const n = Math.ceil(51 * t);
    g.beginPath();
    g.rect(m.x + (1071 - 21 * n) * m.s, m.y, 21 * n * m.s, 462 * m.s);
    g.clip();
    g.strokeStyle = BACK;
    g.lineWidth = 1;
    g.beginPath();
    for (let i = 0; i <= 51; i++) {
      g.moveTo(m.x + i * 21 * m.s, m.y);
      g.lineTo(m.x + i * 21 * m.s, m.y + 462 * m.s);
    }
    for (let j = 0; j <= 22; j++) {
      g.moveTo(m.x, m.y + j * 21 * m.s);
      g.lineTo(m.x + 1071 * m.s, m.y + j * 21 * m.s);
    }
    g.stroke();
    g.restore();
  }
  row(pen, [2, 3, 7]);
};

/** The square of 21 by 21 and the rectangle of 49 by 9 have the same 21 blocks. */
const same = (pen, box, t) => {
  const { g, narrow } = pen;
  const s = Math.min(box.w / 49, box.h / 38);
  const x = box.x + (box.w - 49 * s) / 2;
  const y = box.y + (box.h - 38 * s) / 2;
  const [low, high] = [[x + 14 * s, y + 17 * s], [x, y + 4 * s]];
  g.strokeStyle = TEXT;
  g.lineWidth = 1.5;
  g.strokeRect(...low, 21 * s, 21 * s);
  g.strokeRect(...high, 49 * s, 9 * s);
  const size = narrow ? 16 : 23;
  label(g, "9 × 49", x, high[1] - 8, size, TEXT, "left");
  label(g, "21 × 21", low[0] - 10, low[1] + size * 0.8, size, TEXT, "right");
  for (let r = 0; r < 7; r++)
    for (let c = 0; c < 3; c++) {
      const k = r * 3 + c;
      const u = ease(clamp(t * 2.4 - (k / 20) * 1.4));
      const [a, b] = [[low[0] + c * 7 * s, low[1] + r * 3 * s], [high[0] + r * 7 * s, high[1] + c * 3 * s]];
      const gap = 2 * clamp(t * 12);
      g.fillStyle = tint((r + c) % 3 === 0 || t < 0.02 ? 0 : (r + c) % 3 === 1 ? 1 : 3);
      g.fillRect(mix(a[0], b[0], u) + gap / 2, mix(a[1], b[1], u) + gap / 2, 7 * s - gap, 3 * s - gap);
    }
  label(g, t > 0.02 ? "21 blocks of 7 × 3" : "441 = 441", pen.foot.x + pen.foot.w / 2, pen.foot.y, size);
};

/** A shape that contains itself: the window stands still, and one goes in for ever. */
const forever = (pen, box, shape, wide, seconds) => {
  const { g } = pen;
  const { x, digits, size } = shape;
  const run = still ? 0 : Math.max(0, seconds) * 0.17;
  const turns = Math.floor(run);
  const zoom = size ** (run - turns);
  const m = fit(box, wide, 1);
  const r = x - digits[0];
  // The point that all the rectangles have in common.
  const [cx, cy] = [digits[0] / (1 - 1 / size), (digits[1] * r) / (1 - 1 / size)];
  const X = m.x + (cx - (x - wide)) * m.s;
  const Y = m.y + cy * m.s;
  g.save();
  g.beginPath();
  g.rect(m.x, m.y, wide * m.s, m.s);
  g.clip();
  for (let k = -2; k < 7; k++) {
    const s = (m.s * zoom) / size ** k;
    if (s < 0.5) break;
    const runs = [
      { x: 0, y: 0, s: 1, q: digits[0], across: true, l: 0 },
      { x: digits[0], y: 0, s: r, q: digits[1], across: false, l: 1 },
    ];
    squares(pen, runs, { s, x: X - cx * s, y: Y - cy * s }, { shift: 2 * (k + turns) });
  }
  g.restore();
};

const pie = (pen, box, t) => {
  const { g, narrow } = pen;
  const inner = { x: box.x, y: box.y, w: box.w, h: box.h };
  const maps = LOOK.map((l) => {
    const m = fit({ x: inner.x + inner.w * 0.02, y: inner.y + inner.h * 0.02, w: inner.w * 0.96, h: inner.h * 0.96 }, l.w, l.h);
    return { s: m.s, x: m.x - l.x * m.s, y: m.y - l.y * m.s };
  });
  const i = Math.min(1, Math.floor(t));
  const [a, b] = [maps[i], maps[i + 1]];
  // Between two views there is one point that stays where it is.
  const s = Math.exp(mix(Math.log(a.s), Math.log(b.s), t - i));
  const go = (u, v) => {
    const fixed = (v - u) / (a.s - b.s);
    return u + a.s * fixed - s * fixed;
  };
  g.save();
  g.beginPath();
  g.rect(inner.x, inner.y, inner.w, inner.h);
  g.clip();
  squares(pen, PI, { s, x: go(a.x, b.x), y: go(a.y, b.y) });
  g.restore();
  const large = s / maps[0].s;
  if (large > 1.5) label(g, `${large < 20 ? large.toFixed(0) : Math.round(large / 5) * 5} times larger`, box.x + box.w, box.y - 10, narrow ? 13 : 17, TEXT, "right");
  const stop = Math.round(t);
  row(pen, [[3], [3, 7], [3, 7, 15, 1]][stop], stop === 0 ? "…" : ["", "= 22/7", "= 355/113"][stop]);
};

const thirteen = (pen, box, t) => {
  const { g, o, narrow } = pen;
  const { p, n, digits, runs, rest } = o.prime;
  const half = digits.length / 2;
  const upper = { ...box, h: mix(box.h, box.h * 0.44, t) };
  const m = fit(upper, p, n);
  squares(pen, runs, m, { sides: true, fade: (l) => (l < half ? 1 - 0.72 * t : 1) });
  label(g, `${p} × ${n}`, m.x, m.y - 9, narrow ? 15 : 21, TEXT, "left");
  if (t > 0) {
    const [a, b] = rest;
    const first = runs[half];
    const flat = half % 2 === 0;
    g.save();
    g.globalAlpha *= t;
    g.strokeStyle = TEXT;
    g.lineWidth = 3;
    g.strokeRect(m.x + first.x * m.s, m.y + first.y * m.s, (flat ? a : b) * m.s, (flat ? b : a) * m.s);
    // Its two sides, each with its square, and in them p cells.
    const low = { x: box.x, y: box.y + box.h * 0.54, w: box.w, h: box.h * 0.4 };
    const s = Math.min((low.w - 40) / (a + b), low.h / a);
    const x0 = low.x + (low.w - (a + b) * s - 40) / 2;
    [[a, x0, half], [b, x0 + a * s + 40, half + 1]].forEach(([k, x, l]) => {
      g.fillStyle = tint(l);
      const y = low.y + low.h - k * s;
      const gap = Math.min(2, s * 0.12);
      for (let i = 0; i < k; i++) for (let j = 0; j < k; j++) g.fillRect(x + i * s + gap / 2, y + j * s + gap / 2, s - gap, s - gap);
      label(g, `${k}²`, x + (k * s) / 2, y - 8, narrow ? 16 : 23, TEXT);
    });
    label(g, "+", x0 + a * s + 20, low.y + low.h - 4, narrow ? 20 : 28);
    g.restore();
  }
  row(pen, digits, t > 0.5 ? `   ${rest[0]}² + ${rest[1]}² = ${p}` : "", (i) => Math.min(i, digits.length));
};

const nine = (pen, box) => {
  const { g } = pen;
  const m = fit(box, 33, 32);
  NINE.forEach(([s, x, y], i) => {
    g.fillStyle = PAPERS[[0, 1, 3, 4, 2, 5, 1, 0, 2][i]];
    g.fillRect(m.x + x * m.s + 1, m.y + y * m.s + 1, s * m.s - 2, s * m.s - 2);
    const size = Math.min(s * m.s * 0.42, 40);
    if (size > 5) label(g, String(s), m.x + (x + s / 2) * m.s, m.y + (y + s / 2) * m.s + size * 0.34, size, BACK);
  });
  const all = "33 × 32, nine squares, no two alike";
  const big = pen.narrow ? 15 : 21;
  const lines = within(g, [all], big, pen.foot.w) < big ? ["33 × 32, nine squares,", "no two alike"] : [all];
  const size = within(g, lines, big, pen.foot.w);
  lines.forEach((t, i) => label(g, t, pen.foot.x + pen.foot.w / 2, pen.foot.y + i * size * 1.25, size));
};

/** The second areas: those of squares stand on the line, and the one of the whole hangs below it. */
const ledger = (pen, box) => {
  const { g, narrow } = pen;
  const line = box.y + box.h * 0.5;
  const u = Math.min(box.w / 5.4, box.h * 0.4);
  g.strokeStyle = TEXT;
  g.lineWidth = 2;
  g.beginPath();
  g.moveTo(box.x, line);
  g.lineTo(box.x + box.w, line);
  g.stroke();
  const f = [0.8, 0.35, 1, 0.12, 0.6, 0.9, 0.25];
  const k = (box.w - 6 * 6) / f.reduce((s, v) => s + v, 0);
  let x = box.x;
  f.forEach((v, i) => {
    const s = Math.min(k, u * 1.3) * v;
    g.fillStyle = tint(i);
    g.fillRect(x, line - s - 2, s, s);
    x += s + 6;
  });
  g.fillStyle = PAPERS[1];
  g.fillRect(box.x, line + 2, u * 1.2, u * 1.2);
  const size = narrow ? 15 : 20;
  const all = "f(s)² for each square: never below the line";
  const above = within(g, [all], size, box.w) < size ? ["f(s)² for each square:", "never below the line"] : [all];
  const top = line - Math.min(k, u * 1.3) - 16;
  above.forEach((t, i) => label(g, t, box.x, top - (above.length - 1 - i) * size * 1.25, within(g, above, size, box.w), TEXT, "left"));
  label(g, "−1", box.x + u * 0.6, line + u * 0.78, u * 0.5, BACK);
  const below = "f(1) · f(α) for the whole";
  if (within(g, [below], size, box.w - u * 1.2 - 14) === size) label(g, below, box.x + u * 1.2 + 14, line + u * 0.68, size, TEXT, "left");
  else label(g, below, box.x, line + u * 1.2 + size * 1.4, within(g, [below], size, box.w), TEXT, "left");
};

const powers = ({ g, narrow }, box, unit) => {
  const rows = narrow ? [2, 5, 8, 12, 16] : [1, 2, 3, 5, 8, 12, 16];
  const table = rows.map((k) => {
    // The power is a whole number less the same power of the other root, which soon is too small for the usual digits.
    const other = [1, -1].find((e) => Math.abs(unit + e / unit - Math.round(unit + e / unit)) < 1e-6) / unit;
    const rest = other ** k;
    const near = Math.round(unit ** k + rest);
    const places = Math.max(5, Math.ceil(-Math.log10(Math.abs(rest))) + 1);
    return {
      name: `ε${[...String(k)].map((d) => "⁰¹²³⁴⁵⁶⁷⁸⁹"[d]).join("")}`,
      whole: String(rest > 0 ? near - 1 : near),
      part: `.${(rest > 0 ? 1 - rest : -rest).toFixed(places).slice(2)}`,
      close: Math.abs(rest) < 0.02,
    };
  });
  // Three columns, and all points of the numbers below one another.
  let size = Math.min(box.h / (rows.length * 1.32), narrow ? 19 : 27);
  g.font = `400 ${size}px ${FACE}`;
  const widest = (key) => Math.max(...table.map((r) => g.measureText(r[key]).width));
  const columns = [widest("name"), widest("whole"), widest("part")];
  const need = columns[0] + size + columns[1] + columns[2];
  const s = Math.min(1, box.w / need);
  size *= s;
  const x = box.x + (box.w - need * s) / 2;
  const point = x + (need - columns[2]) * s;
  table.forEach((r, i) => {
    const y = box.y + size * (1 + 1.3 * i);
    label(g, r.name, x, y, size, GOLD, "left");
    label(g, r.whole, point, y, size, TEXT, "right");
    label(g, r.part, point, y, size, r.close ? GOLD : TEXT, "left");
  });
};
