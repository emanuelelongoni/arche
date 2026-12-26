// One short list in many places: a game with numbers on a net, the curve on which it runs, the roots it counts, mirrors on a sphere,
// the dimensions of the actions of a group, lines in a plane, a packing in eight dimensions, and what comes after the list.
import { clamp, ease, hint, mix, still, used } from "./engine.js";

const PAPER = "#1B2FBF";
const INK = "#F4F2FF";
const DIM = "#8F9BF0";
const DEEP = "#13208C";
const RED = "#FF5A4F";
const GOLD = "#FFC53D";
const FACE = "Spectral, serif";
const TAU = 2 * Math.PI;

// ── Nets ─────────────────────────────────────────────────────────────────────────────────────
/** Three arms with p, q and r knots, each counted with the middle, which is number 0. The places are in steps from the middle. */
export const star = (p, q, r) => {
  const at = [[0, 0]];
  const threads = [];
  for (const [n, dx, dy] of [[p, 0, -1], [q, -1, 0], [r, 1, 0]]) {
    for (let i = 1; i < n; i++) {
      threads.push([i === 1 ? 0 : at.length - 1, at.length]);
      at.push([dx * i, dy * i]);
    }
  }
  return { at, threads };
};
export const ring = (n) => ({
  at: Array.from({ length: n }, (_, i) => [1.35 * Math.sin((TAU * i) / n), -1.35 * Math.cos((TAU * i) / n)]),
  threads: Array.from({ length: n }, (_, i) => [i, (i + 1) % n]),
  weights: Array(n).fill(1),
});
const cross = { at: [[0, 0], [0, -1], [1, 0], [0, 1], [-1, 0]], threads: [[0, 1], [0, 2], [0, 3], [0, 4]], weights: [2, 1, 1, 1, 1] };
export const fork = (k) => ({
  at: [...Array.from({ length: k }, (_, i) => [i, 0]), [-0.75, -0.75], [-0.75, 0.75], [k - 0.25, -0.75], [k - 0.25, 0.75]],
  threads: [...Array.from({ length: k - 1 }, (_, i) => [i, i + 1]), [0, k], [0, k + 1], [k - 1, k + 2], [k - 1, k + 3]],
  weights: [...Array(k).fill(2), 1, 1, 1, 1],
});
/** The weights of the balanced nets with three arms fall evenly from the middle to the ends. */
const even = (p, q, r, w) => ({ ...star(p, q, r), weights: [w, ...[p, q, r].flatMap((n) => Array.from({ length: n - 1 }, (_, i) => (w * (n - 1 - i)) / n))] });
export const BALANCED = { ring: ring(6), cross, long: fork(4), six: even(3, 3, 3, 3), seven: even(2, 4, 4, 4), eight: even(2, 3, 6, 6) };
export const beside = (net) => {
  const n = net.at.map(() => []);
  for (const [a, b] of net.threads) n[a].push(b), n[b].push(a);
  return n;
};
/** One move: the knot loses its minus, and each neighbour pays as much. */
export const press = (near, c, v) => {
  const t = -c[v];
  c[v] = t;
  for (const u of near[v]) c[u] -= t;
  return t;
};
/** All roots of a net of the list. They come from the single ones by exchanging. */
export const roots = (net) => {
  const near = beside(net);
  const list = net.at.map((_, i) => net.at.map((_, j) => +(i === j)));
  const seen = new Set(list.map(String));
  for (const x of list)
    net.at.forEach((_, v) => {
      const y = [...x];
      y[v] = near[v].reduce((n, u) => n + x[u], 0) - x[v];
      if (!seen.has(String(y))) seen.add(String(y)), list.push(y);
    });
  return list;
};
const sum = (a) => a.reduce((n, x) => n + x, 0);
const dot = (a, b) => a.reduce((n, x, i) => n + x * b[i], 0);
/** Places for the points of the grid in as many dimensions as there are knots; the first two span the plane of the most symmetrical shadow. */
export const space = (net) => {
  const n = net.at.length;
  const near = beside(net);
  const inner = (x, y) => sum(x.map((a, v) => a * (2 * y[v] - sum(near[v].map((u) => y[u])))));
  // The direction that one step of adding neighbours only makes longer, separately on the knots of either colour.
  const colour = Array(n).fill(-1);
  const line = [0];
  colour[0] = 0;
  for (const v of line) for (const u of near[v]) if (colour[u] < 0) (colour[u] = 1 - colour[v]), line.push(u);
  let w = Array(n).fill(1);
  for (let i = 0; i < 4000; i++) {
    w = w.map((x, v) => x + sum(near[v].map((u) => w[u])));
    const l = Math.hypot(...w);
    w = w.map((x) => x / l);
  }
  const frame = [];
  for (const s of [w.map((x, v) => (colour[v] ? 0 : x)), w.map((x, v) => (colour[v] ? x : 0)), ...net.at.map((_, i) => net.at.map((_, j) => +(i === j)))]) {
    let x = s;
    for (const f of frame) {
      const k = inner(x, f);
      x = x.map((a, i) => a - k * f[i]);
    }
    const l = Math.sqrt(Math.max(0, inner(x, x)));
    if (l > 1e-6) frame.push(x.map((a) => a / l));
  }
  return (x) => frame.map((f) => inner(x, f));
};

// ── Mirrors ──────────────────────────────────────────────────────────────────────────────────
const cross3 = (a, b) => [a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0]];
const times = (m, v) => m.map((r) => r[0] * v[0] + r[1] * v[1] + r[2] * v[2]);
/**
 * The triangle with the angles π/p, π/q, π/r and its images in its sides: on the sphere (curve 1), or on the shell x² + y² - z² = -1 (curve -1).
 * Each is given by its three corners and by whether it is turned over.
 */
export const mirrors = (p, q, r, curve, most) => {
  const [cp, cq, cr] = [p, q, r].map((n) => -Math.cos(Math.PI / n));
  // Normals with the products -cos: a at right angles to nothing yet, b in the plane of the first two, c with a third part of the sign of the curve.
  const a = [1, 0, 0];
  const s = Math.sqrt(1 - cp * cp);
  const b = [cp, s, 0];
  const y = (cq - cp * cr) / s;
  const c = [cr, y, Math.sqrt(Math.abs(1 - cr * cr - y * y))];
  const J = [1, 1, curve];
  const inner = (u, v) => u[0] * v[0] + u[1] * v[1] + curve * u[2] * v[2];
  const corner = (u, v, w) => {
    let x = cross3(u.map((k, i) => k * J[i]), v.map((k, i) => k * J[i]));
    const l = Math.sqrt(Math.abs(inner(x, x)));
    x = x.map((k) => k / l);
    if (curve < 0 ? x[2] < 0 : inner(x, w) < 0) x = x.map((k) => -k);
    return x;
  };
  const first = [corner(a, b, c), corner(b, c, a), corner(c, a, b)];
  const reflect = (x, n) => {
    const k = 2 * inner(x, n);
    return x.map((v, i) => v - k * n[i]);
  };
  // Go on by reflecting the corners of a known triangle in one of its own sides.
  const list = [{ at: first, odd: 0 }];
  const key = (t) => [0, 1, 2].map((i) => Math.round(1e4 * (t[0][i] + t[1][i] + t[2][i]))).join();
  const seen = new Set([key(first)]);
  for (const t of list) {
    if (list.length >= most) break;
    for (let i = 0; i < 3; i++) {
      const [u, v] = [t.at[(i + 1) % 3], t.at[(i + 2) % 3]].map((x) => x.map((k, j) => k * J[j]));
      let n = cross3(u, v);
      const l = Math.sqrt(Math.abs(inner(n, n)));
      n = n.map((k) => k / l);
      const next = t.at.map((x, j) => (j === i ? reflect(x, n) : x));
      const name = key(next);
      if (!seen.has(name)) seen.add(name), list.push({ at: next, odd: 1 - t.odd });
    }
  }
  return list;
};
/** The same in the ordinary plane, for the angles π/2, π/3, π/6. */
const flatMirrors = (most) => {
  const list = [{ at: [[0, 0], [0.42, 0], [0.42, 0.42 / Math.sqrt(3)]], odd: 0 }];
  const key = (t) => t.reduce((s, x) => [s[0] + x[0], s[1] + x[1]], [0, 0]).map((k) => Math.round(1e4 * k)).join();
  const seen = new Set([key(list[0].at)]);
  for (const t of list) {
    if (list.length >= most) break;
    for (let i = 0; i < 3; i++) {
      const [u, v] = [t.at[(i + 1) % 3], t.at[(i + 2) % 3]];
      const d = [v[0] - u[0], v[1] - u[1]];
      const x = t.at[i];
      const k = ((x[0] - u[0]) * d[0] + (x[1] - u[1]) * d[1]) / (d[0] ** 2 + d[1] ** 2);
      const next = t.at.map((y, j) => (j === i ? [2 * (u[0] + k * d[0]) - x[0], 2 * (u[1] + k * d[1]) - x[1]] : y));
      if (!seen.has(key(next))) seen.add(key(next)), list.push({ at: next, odd: 1 - t.odd });
    }
  }
  return list;
};

// ── Two knots and their curve ────────────────────────────────────────────────────────────────
/** The corners of the walk with k threads between the two knots, from the numbers a. */
export const walk = (k, a, most = 14) => {
  const c = [...a];
  const x = [0, 0];
  const way = [[0, 0]];
  while (way.length < most) {
    const v = c[0] < 0 && (c[1] >= 0 || way.length === 1 || way.at(-1)[0] === way.at(-2)[0]) ? 0 : c[1] < 0 ? 1 : -1;
    if (v < 0) return { way, over: true, c };
    const t = -c[v];
    x[v] += t;
    c[v] = t;
    c[1 - v] -= k * t;
    way.push([...x]);
  }
  return { way, over: false, c };
};

const NAMES = { 6: "E₆", 7: "E₇", 8: "E₈" };
const GROUPS = {
  gtetra: { net: BALANCED.six, name: "tetrahedron", n: 12 },
  gcube: { net: BALANCED.seven, name: "cube", n: 24 },
  gicosa: { net: BALANCED.eight, name: "dodecahedron", n: 60 },
};
const LINES = [0.12, 0.8, 1.55, 2.3];

export default {
  setup() {
    const o = this;
    Object.assign(o, {
      net: null, c: [], moves: 0, auto: false, next: 0, pulse: null, station: -1,
      arms: [3, 5], threads: 1, begin: [-5, -3], solid: [2, 3, 5], spin: [0.5, -0.35], group: "gicosa", knot: 0,
      lines: [...LINES], count: 4, change: null, angle: 0.0, turning: false, last: 6, held: null, spots: [],
    });
    const lay = (net, c) => Object.assign(o, { net, near: beside(net), c, moves: 0, auto: false, pulse: null });
    const some = (net) => {
      const c = net.at.map(() => Math.floor(Math.random() * 8) - 4);
      if (c.every((x) => x >= 0)) c[0] = -3;
      return c;
    };
    const one = (net) => net.at.map((_, i) => (i ? 0 : -1));
    o.lay = lay;
    /** What lies on the table when a section begins. */
    o.open = (k) => {
      if (k === 0) lay(star(2, 3, 3), [2, 1, -1, 3, -4, 1]);
      if (k === 1) lay(BALANCED.cross, one(BALANCED.cross));
      if (k === 2) o.pick(...o.arms);
      if (k === 4) lay(star(2, 3, 5), Array(8).fill(-1));
    };
    o.pick = (q, r) => {
      o.arms = [q, r];
      const net = star(2, q, r);
      lay(net, some(net));
    };
    o.push = (v) => {
      if (!(o.c[v] < 0)) return;
      const t = press(o.near, o.c, v);
      o.moves++;
      o.pulse = { v, t, when: performance.now() };
    };
    lay(star(2, 3, 3), [2, 1, -1, 3, -4, 1]);
    const act = {
      play: () => (o.auto = !o.auto),
      deal: () => lay(o.net, some(o.net)),
      any: () => lay(o.net, some(o.net)),
      ones: () => lay(o.net, Array(o.net.at.length).fill(-1)),
      ...Object.fromEntries(Object.entries(BALANCED).map(([k, net]) => [k, () => (lay(net, one(net)), (o.auto = true))])),
      one: () => (o.threads = 1),
      two: () => (o.threads = 2),
      three: () => (o.threads = 3),
      tetra: () => (o.solid = [2, 3, 3]),
      cube: () => (o.solid = [2, 3, 4]),
      icosa: () => (o.solid = [2, 3, 5]),
      prism: () => (o.solid = [2, 2, 6]),
      ...Object.fromEntries(Object.keys(GROUPS).map((k) => [k, () => Object.assign(o, { group: k, knot: 0 })])),
      threelines: () => Object.assign(o, { count: 3, lines: [...LINES], change: null }),
      fourlines: () => Object.assign(o, { count: 4, lines: [...LINES], change: null }),
      straight: () => (o.change ??= { ...straighten(o.lines), since: performance.now() }),
      still: () => Object.assign(o, { turning: false, home: true }),
      turning: () => Object.assign(o, { turning: true, home: false }),
      r5: () => (o.last = 5),
      r6: () => (o.last = 6),
      r7: () => (o.last = 7),
    };
    o.el.addEventListener("click", (e) => act[e.target.closest?.("[data-do]")?.dataset.do]?.());
    const at = (e) => {
      const r = o.cv.getBoundingClientRect();
      return [e.clientX - r.left, e.clientY - r.top];
    };
    const near = ([x, y]) => {
      let best = null;
      for (const s of o.spots) {
        const d = Math.hypot(x - s.x, y - s.y);
        if (d < s.r && (!best || d < best.d)) best = { d, s };
      }
      return best?.s;
    };
    o.cv.addEventListener("pointerdown", (e) => {
      const q = at(e);
      const s = near(q);
      if (!s) return;
      used[`lists${o.k}`] = 1;
      s.act?.(q);
      if (!s.move) return;
      o.held = { move: s.move, from: q };
      o.cv.setPointerCapture(e.pointerId);
      e.preventDefault();
    });
    o.cv.addEventListener("pointermove", (e) => {
      const q = at(e);
      if (o.held) {
        o.held.move(q, [q[0] - o.held.from[0], q[1] - o.held.from[1]]);
        o.held.from = q;
      } else o.cv.style.cursor = near(q) ? "pointer" : "";
    });
    for (const n of ["pointerup", "pointercancel"]) o.cv.addEventListener(n, () => (o.held = null));
    o.cv.addEventListener("touchstart", (e) => {
      if (o.held) e.preventDefault();
    }, { passive: false });
  },

  draw(p) {
    const o = this;
    const g = o.cv.getContext("2d");
    const scale = o.cv.width / o.w;
    g.setTransform(scale, 0, 0, scale, 0, 0);
    g.globalAlpha = 1;
    g.fillStyle = PAPER;
    g.fillRect(0, 0, o.w, o.h);
    o.k = clamp(Math.round(p), 0, 10);
    if (o.k !== o.station) {
      o.station = o.k;
      o.open(o.k);
    }
    o.spots = [];
    const small = o.narrow;
    const now = performance.now();
    const pen = { g, o, small, px: small ? 15 : 20, now, b: { ...o.r }, alpha: clamp(1.6 - 2.6 * Math.abs(p - o.k)) };
    if (o.auto && now > o.next) {
      const low = o.c.flatMap((x, v) => (x < 0 ? [v] : []));
      if (low.length) o.push(low[Math.floor(Math.random() * low.length)]);
      else o.auto = false;
      o.next = now + (o.k === 4 ? Math.max(70, 420 - 14 * o.moves) : 480);
    }
    g.globalAlpha = pen.alpha;
    [game, scale_, table, curve, count, solid, group, lines, gosset, after, plate][o.k](pen);
    g.globalAlpha = 1;
  },
};

// ── Drawing ──────────────────────────────────────────────────────────────────────────────────
const word = (g, text, x, y, px, colour = INK, align = "center", weight = 400) => {
  g.font = `${weight} ${px}px ${FACE}`;
  g.textAlign = align;
  g.fillStyle = colour;
  g.fillText(text, x, y);
};
const ball = (g, x, y, r, colour, rim = null, line = 2) => {
  g.beginPath();
  g.arc(x, y, r, 0, TAU);
  if (colour) {
    g.fillStyle = colour;
    g.fill();
  }
  if (!rim) return;
  g.strokeStyle = rim;
  g.lineWidth = line;
  g.stroke();
};
const line = (g, points, colour, w, dash = []) => {
  g.beginPath();
  points.forEach((q, i) => (i ? g.lineTo(...q) : g.moveTo(...q)));
  g.strokeStyle = colour;
  g.lineWidth = w;
  g.setLineDash(dash);
  g.stroke();
  g.setLineDash([]);
};
const tip = (pen, text, y) => hint(pen.g, `lists${pen.o.k}`, text, pen.b.x + pen.b.w / 2, y, pen.alpha, INK, `italic 400 ${pen.px}px ${FACE}`);
const signed = (x) => String(x).replace("-", "−");
const plural = (n) => `${n} ${n === 1 ? "move" : "moves"}`;

/** Fits a net into a part of the picture. Gives the places of its knots and the length of a step. */
const fit = (net, b, most = 150) => {
  const xs = net.at.map((q) => q[0]);
  const ys = net.at.map((q) => q[1]);
  const [x0, x1, y0, y1] = [Math.min(...xs), Math.max(...xs), Math.min(...ys), Math.max(...ys)];
  const u = Math.min(most, b.w / (x1 - x0 + 0.9), b.h / (y1 - y0 + 0.9));
  const [cx, cy] = [b.x + b.w / 2 - (u * (x0 + x1)) / 2, b.y + b.h / 2 - (u * (y0 + y1)) / 2];
  return { u, place: net.at.map(([x, y]) => [cx + u * x, cy + u * y]) };
};
/** The net with its numbers. A red knot can be pressed. */
const numbers = (pen, b, weights) => {
  const { g, o, now } = pen;
  const { u, place } = fit(o.net, b);
  const r = Math.min(36, u * 0.33);
  for (const [a, z] of o.net.threads) line(g, [place[a], place[z]], INK, Math.max(2, r * 0.13));
  const t = o.pulse ? (now - o.pulse.when) / 420 : 2;
  if (t < 1 && !still)
    for (const v of o.near[o.pulse.v]) {
      const [[x, y], [X, Y]] = [place[o.pulse.v], place[v]];
      ball(g, mix(x, X, ease(t)), mix(y, Y, ease(t)), r * 0.3, RED);
    }
  o.c.forEach((c, v) => {
    const [x, y] = place[v];
    const low = c < 0;
    const beat = low && !o.auto && !still ? 1 + 0.05 * Math.sin(now / 260 + v) : 1;
    ball(g, x, y, r * beat, low ? RED : INK);
    const text = signed(c);
    word(g, text, x, y + r * 0.33, r * (text.length > 3 ? 0.62 : text.length > 2 ? 0.8 : 1), low ? "#fff" : DEEP, "center", 600);
    if (weights) {
      const beneath = o.net.at.some(([X, Y]) => Math.abs(X - o.net.at[v][0]) < 0.1 && Y - o.net.at[v][1] > 0.5 && Y - o.net.at[v][1] < 1.1);
      word(g, String(weights[v]), beneath ? x + r * 1.45 : x, beneath ? y + r * 0.3 : y + r * 1.75, Math.max(14, r * 0.7), GOLD, "center", 600);
    }
    if (low) o.spots.push({ x, y, r: Math.max(24, r * 1.25), act: () => o.push(v) });
  });
};
const state = (pen, y) => {
  const { g, o, b, px } = pen;
  const over = o.c.every((x) => x >= 0);
  word(g, over ? `The game is over, after ${plural(o.moves)}.` : o.moves ? plural(o.moves) : "Nothing has been pressed yet.", b.x + b.w / 2, y, px * 1.1, over ? GOLD : INK, "center", 600);
};

const game = (pen) => {
  const { b, px } = pen;
  state(pen, b.y + px * 1.2);
  numbers(pen, { x: b.x, y: b.y + px * 2.4, w: b.w, h: b.h - px * 5 });
  tip(pen, "Press a red number", b.y + b.h - px * 0.6);
};
const scale_ = (pen) => {
  const { g, o, b, px } = pen;
  const w = o.net.weights;
  numbers(pen, { x: b.x, y: b.y + px * 2.4, w: b.w, h: b.h - px * 6.4 }, w);
  word(g, plural(o.moves), b.x + b.w / 2, b.y + px * 1.2, px * 1.1, INK, "center", 600);
  if (w) word(g, `The sum of weight times number: ${signed(dot(w, o.c))}`, b.x + b.w / 2, b.y + b.h - px * 2, px * 1.1, GOLD, "center", 600);
  tip(pen, "Press a red number, and watch the sum", b.y + b.h - px * 0.4);
};

/** The nets with the arms 2, q, r. */
const table = (pen) => {
  const { g, o, b, small, px } = pen;
  const [Q, R] = [5, 9];
  const cell = Math.min(b.w / (R + 0.6), (b.h * (small ? 0.42 : 0.46)) / Q);
  const x0 = b.x + (b.w - cell * (R - 1)) / 2 + cell * 0.2;
  const y0 = b.y + b.h - cell * Q + cell * 0.2;
  numbers(pen, { x: b.x, y: b.y + px * 1.8, w: b.w, h: y0 - b.y - px * 4.6 });
  state(pen, b.y + px);
  for (let q = 2; q <= Q; q++) word(g, String(q), x0 - cell * 0.4, y0 + cell * (q - 1.5) + px * 0.3, px, DIM);
  for (let r = 2; r <= R; r++) word(g, String(r), x0 + cell * (r - 1.5), y0 - px * 0.5, px, DIM);
  word(g, "q", x0 - cell * 0.4, y0 - px * 0.5, px, DIM);
  word(g, "r", x0 + cell * (R - 0.75), y0 - px * 0.5, px, DIM);
  for (let q = 2; q <= Q; q++)
    for (let r = 2; r <= R; r++) {
      const s = q * r + 2 * r + 2 * q - 2 * q * r;
      const [x, y] = [x0 + cell * (r - 2), y0 + cell * (q - 2)];
      g.fillStyle = s > 0 ? INK : s === 0 ? GOLD : DEEP;
      g.fillRect(x + 2, y + 2, cell - 4, cell - 4);
      const n = q + r;
      const name = s <= 0 ? "" : Math.min(q, r) === 2 ? `D${sub(n)}` : NAMES[n];
      word(g, name, x + cell / 2, y + cell / 2 + cell * 0.12, cell * 0.36, DEEP, "center", 600);
      if (q === o.arms[0] && r === o.arms[1]) {
        g.strokeStyle = RED;
        g.lineWidth = 4;
        g.strokeRect(x + 3, y + 3, cell - 6, cell - 6);
      }
      o.spots.push({ x: x + cell / 2, y: y + cell / 2, r: cell * 0.52, act: () => o.pick(q, r) });
    }
};
const sub = (n) => [...String(n)].map((d) => "₀₁₂₃₄₅₆₇₈₉"[d]).join("");

/** The walk of a game on two knots, and the conic on which it runs. */
const curve = (pen) => {
  const { g, o, b, small, px } = pen;
  const k = o.threads;
  const a = o.begin;
  const { way, over, c } = walk(k, a, k === 1 ? 14 : k === 2 ? 9 : 5);
  // The two knots with their first numbers, which are dragged up and down.
  const top = { x: b.x + b.w * 0.28, w: b.w * 0.44, y: b.y + px * 2.2 };
  const r = small ? 21 : 30;
  for (let i = 0; i < k; i++) {
    const d = (i - (k - 1) / 2) * r * 0.42;
    line(g, [[top.x, top.y + d], [top.x + top.w, top.y + d]], INK, 3);
  }
  a.forEach((n, i) => {
    const x = top.x + top.w * i;
    ball(g, x, top.y, r, n < 0 ? RED : INK);
    word(g, signed(n), x, top.y + r * 0.33, r, n < 0 ? "#fff" : DEEP, "center", 600);
    let from = 0;
    o.spots.push({ x, y: top.y, r: r * 1.7, act: () => (from = 0), move: (_, d) => {
      from -= d[1];
      const step = Math.trunc(from / 14);
      if (!step) return;
      from -= step * 14;
      o.begin = o.begin.map((m, j) => (j === i ? clamp(m + step, -9, 4) : m));
    } });
  });
  const f = { x: b.x + px * 1.6, y: b.y + px * 5.6, w: b.w - px * 3, h: b.h - px * 9.4 };
  const far = Math.max(3, ...way.flat()) * (k === 1 ? 1.25 : 1.12);
  o.far = o.far && !still ? mix(o.far, far, 0.14) : far;
  const u = Math.min(f.w, f.h) / (o.far * 1.18);
  const [X, Y] = [(x) => f.x + (f.w - Math.min(f.w, f.h)) / 2 + u * (x + o.far * 0.14), (y) => f.y + f.h - u * (y + o.far * 0.14)];
  line(g, [[X(-o.far * 0.12), Y(0)], [X(o.far), Y(0)]], DIM, 1.5);
  line(g, [[X(0), Y(-o.far * 0.12)], [X(0), Y(o.far)]], DIM, 1.5);
  word(g, "x", X(o.far) + px * 0.2, Y(0) + px, px, DIM);
  word(g, "y", X(0) - px * 0.8, Y(o.far) + px * 0.6, px, DIM);
  // The curve x² - kxy + y² + ax + by = 0, by its two values of y for each x and the two values of x for each y.
  g.save();
  g.beginPath();
  g.rect(f.x - px, f.y - px, f.w + 2 * px, f.h + 2 * px);
  g.clip();
  g.fillStyle = GOLD;
  const solve = (x, i) => {
    const m = a[1 - i] - k * x;
    const d = m * m - 4 * (x * x + a[i] * x);
    return d < 0 ? [] : [(-m - Math.sqrt(d)) / 2, (-m + Math.sqrt(d)) / 2];
  };
  const n = 900;
  for (let i = 0; i <= n; i++) {
    const x = mix(-0.14, 1.06, i / n) * o.far;
    for (const y of solve(x, 0)) g.fillRect(X(x) - 1.5, Y(y) - 1.5, 3, 3);
    for (const y of solve(x, 1)) g.fillRect(X(y) - 1.5, Y(x) - 1.5, 3, 3);
  }
  g.restore();
  line(g, way.map(([x, y]) => [X(x), Y(y)]), INK, 3.5);
  way.forEach(([x, y], i) => ball(g, X(x), Y(y), i ? (small ? 4.5 : 6) : small ? 6 : 8, i ? RED : INK, INK, 1.5));
  if (still || way.length > 1) {
    const s = still ? way.length - 1 : (pen.now / 700) % (way.length + 1);
    const i = Math.min(way.length - 2, Math.floor(s));
    const t = ease(clamp(s - i));
    if (i >= 0) ball(g, X(mix(way[i][0], way[i + 1][0], t)), Y(mix(way[i][1], way[i + 1][1], t)), small ? 8 : 11, null, "#fff", 3);
  }
  const over_ = way.length - 1;
  word(g, over ? (over_ ? `Over after ${plural(over_)}, with ${signed(c[0])} and ${signed(c[1])}` : "Nothing is below zero") : "It goes on without end", b.x + b.w / 2, b.y + b.h - px * 1.9, px * 1.1, over ? INK : GOLD, "center", 600);
  tip(pen, "Drag the two numbers up or down", b.y + b.h - px * 0.4);
};

/** The roots of the last net, for the two places where they are shown. */
let e8 = null;
const figure = () => {
  if (e8) return e8;
  const net = star(2, 3, 5);
  const list = roots(net);
  const place = space(net);
  const at = list.map(place);
  const pairs = [];
  at.forEach((x, i) => at.forEach((y, j) => i < j && Math.abs(dot(x, y) - 1) < 1e-6 && pairs.push([i, j])));
  return (e8 = { list, at, pairs, large: list.map((x) => x.every((n) => n >= 0)) });
};
const count = (pen) => {
  const { g, o, b, small, px } = pen;
  const { list, at, large } = figure();
  const high = b.h * (small ? 0.27 : 0.25);
  numbers(pen, { x: b.x, y: b.y + px * 1.4, w: b.w, h: high });
  const R = Math.min(b.w, b.h - high - px * 5) / 2;
  const [cx, cy] = [b.x + b.w / 2, b.y + high + px * 2.2 + R];
  const u = (R * 0.96) / Math.max(...at.map((x) => Math.hypot(x[0], x[1])));
  let red = 0;
  list.forEach((x, i) => {
    const v = dot(x, o.c);
    const bad = large[i] && v < 0;
    red += bad;
    ball(g, cx + u * at[i][0], cy - u * at[i][1], large[i] ? (small ? 4.6 : 7) : small ? 1.6 : 2.4, bad ? RED : large[i] ? INK : DIM);
  });
  word(g, `${plural(o.moves)}, and ${red} large ${red === 1 ? "dot is" : "dots are"} red`, cx, b.y + b.h - px * 1.7, px * 1.1, red ? INK : GOLD, "center", 600);
  tip(pen, "Press a red number in the net", b.y + b.h - px * 0.2);
};

const turned = ([x, y, z], [a, c]) => {
  const [X, Z] = [x * Math.cos(a) + z * Math.sin(a), -x * Math.sin(a) + z * Math.cos(a)];
  return [X, y * Math.cos(c) - Z * Math.sin(c), y * Math.sin(c) + Z * Math.cos(c)];
};
const tiles = new Map();
const tiling = (p, q, r, curve, most) => {
  const k = [p, q, r].join();
  if (!tiles.has(k)) tiles.set(k, curve ? mirrors(p, q, r, curve, most) : flatMirrors(most));
  return tiles.get(k);
};
const unit = (v) => {
  const l = Math.hypot(...v);
  return v.map((x) => x / l);
};
/** The sphere with the images of one triangle. */
const sphere = (pen, arms, cx, cy, R) => {
  const { g, o } = pen;
  const list = tiling(...arms, 1, 400);
  ball(g, cx, cy, R, DEEP);
  list.forEach(({ at, odd }, i) => {
    const edge = [];
    for (let s = 0; s < 3; s++) for (let j = 0; j < 9; j++) edge.push(turned(unit(at[s].map((x, l) => mix(x, at[(s + 1) % 3][l], j / 9))), o.spin));
    if (edge.every((q) => q[2] <= 0)) return;
    g.beginPath();
    edge.forEach(([x, y, z], j) => {
      // What lies behind the horizon is moved onto it.
      const l = z < 0 ? Math.hypot(x, y) : 1;
      g[j ? "lineTo" : "moveTo"](cx + (R * x) / l, cy - (R * y) / l);
    });
    g.closePath();
    g.fillStyle = i === 0 ? RED : odd ? INK : PAPER;
    g.fill();
    g.strokeStyle = GOLD;
    g.lineWidth = 1.3;
    g.stroke();
  });
  return list.length;
};
const solid = (pen) => {
  const { g, o, b, small, px } = pen;
  const R = Math.min(b.w * 0.46, (b.h - px * 5.5) / 2);
  const [cx, cy] = [b.x + b.w / 2, b.y + R + px * 0.5];
  if (!o.held && !still) o.spin[0] += 0.0025;
  const n = sphere(pen, o.solid, cx, cy, R);
  o.spots.push({ x: cx, y: cy, r: R, move: (_, d) => (o.spin = [o.spin[0] + d[0] / R, clamp(o.spin[1] + d[1] / R, -1.5, 1.5)]) });
  const s = o.solid;
  word(g, `1/${s[0]} + 1/${s[1]} + 1/${s[2]} = 1 + 2/${n / 2}`, cx, cy + R + px * 2.1, px * 1.25, GOLD, "center", 600);
  word(g, `${n} triangles, ${n / 2} rotations`, cx, cy + R + px * 3.8, px * 1.05, INK);
  tip(pen, "Drag to turn", b.y + b.h + px * (small ? 0.2 : 0.4));
};

/** The dimensions on the balanced net of a group. */
const group = (pen) => {
  const { g, o, b, px, now } = pen;
  const { net, name, n } = GROUPS[o.group];
  const near = beside(net);
  const w = net.weights;
  const { u, place } = fit(net, { x: b.x, y: b.y + px, w: b.w, h: b.h - px * 7 });
  o.knot = clamp(o.knot, 0, w.length - 1);
  for (const [a, z] of net.threads) line(g, [place[a], place[z]], a === o.knot || z === o.knot ? GOLD : DIM, a === o.knot || z === o.knot ? 5 : 2.5);
  const spare = w.lastIndexOf(1);
  w.forEach((d, v) => {
    const [x, y] = place[v];
    const r = Math.min(u * 0.42, 52) * (0.6 + 0.066 * d);
    const on = v === o.knot;
    const by = near[o.knot].includes(v);
    ball(g, x, y, r * (on && !still ? 1 + 0.03 * Math.sin(now / 300) : 1), on ? RED : by ? GOLD : v === spare ? null : INK, v === spare && !by && !on ? INK : null, 2.5);
    word(g, String(d), x, y + r * 0.34, r * 1.05, on ? "#fff" : v === spare && !by ? INK : DEEP, "center", 600);
    o.spots.push({ x, y, r: u * 0.5, act: () => (o.knot = v) });
  });
  const parts = near[o.knot].map((v) => w[v]);
  const cx = b.x + b.w / 2;
  word(g, `2 · ${w[o.knot]} = ${parts.join(" + ")}`, cx, b.y + b.h - px * 4.6, px * 1.5, GOLD, "center", 600);
  word(g, `${name}: the squares add up to ${sum(w.map((d) => d * d))} = 2 · ${n}`, cx, b.y + b.h - px * 2.6, px * (pen.small ? 0.98 : 1.05), INK);
  tip(pen, "Press a knot", b.y + b.h - px * 0.6);
};

/** What is left of the fourth line when the first three have become y = 0, x = 0 and y = x. */
export const ratio = ([a, b, c, d]) => (Math.sin(d - a) * Math.sin(b - c)) / (Math.sin(b - d) * Math.sin(c - a));
const wedge = (a, b) => a[0] * b[1] - a[1] * b[0];
/**
 * The change of coordinates that makes the first three lines y = 0, x = 0 and y = x, as a path of invertible maps, the same for all lines.
 * If it exchanges left and right, the plane is first turned over like a sheet of glass (`over`).
 */
export const straighten = (angles) => {
  const v = angles.map((t) => [Math.cos(t), Math.sin(t)]);
  const parts = (over) => {
    const [a, b, c] = v.map(([x, y]) => [x, over ? -y : y]);
    const [k, l] = [wedge(a, c), wedge(c, b)];
    return [[k * b[1], -k * b[0]], [-l * a[1], l * a[0]]];
  };
  const over = wedge(...parts(false)) < 0;
  let m = parts(over);
  const size = Math.sqrt(wedge(...m));
  m = m.map((r) => r.map((q) => q / size));
  // A rotation after a positive map: both can be reached from the identity without ever losing a dimension.
  const turn = Math.atan2(m[1][0] - m[0][1], m[0][0] + m[1][1]);
  const [c, s] = [Math.cos(turn), Math.sin(turn)];
  const p = [m[0].map((q, i) => c * q + s * m[1][i]), m[0].map((q, i) => -s * q + c * m[1][i])];
  const at = (t) => {
    const flat = over ? Math.cos(Math.PI * clamp(t * 2)) : 1;
    const e = ease(over ? clamp(t * 2 - 1) : t);
    const go = ([x, y]) => {
      const q = p.map((r, i) => (1 - e) * [x, y][i] + e * (r[0] * x + r[1] * y));
      const [u, w] = [Math.cos(e * turn), Math.sin(e * turn)];
      return [u * q[0] - w * q[1], w * q[0] + u * q[1]];
    };
    return { flat, lines: v.map(([x, y]) => (over && t < 0.5 ? [x, y * flat] : go([x, over ? -y : y]))) };
  };
  return { at, over, left: ratio(angles) };
};
const lines = (pen) => {
  const { g, o, b, small, px } = pen;
  let seen = null;
  if (o.change) {
    const t = still ? 1 : (pen.now - o.change.since) / (o.change.over ? 2600 : 1500);
    if (t < 1) seen = o.change.at(clamp(t));
    else {
      // Each line keeps the end at which its number stands.
      const rest = [0, Math.PI / 2, Math.PI / 4, Math.atan(o.change.left)];
      o.lines = o.change.at(1).lines.map(([x, y], i) => (Math.cos(rest[i]) * x + Math.sin(rest[i]) * y < 0 ? rest[i] + Math.PI : rest[i]));
      o.change = null;
    }
  }
  const left = o.change ? o.change.left : ratio(o.lines);
  // While the plane is being turned over, one sees the disc from the side.
  const flat = seen && o.change.over && seen.flat > -1 ? seen.flat : null;
  const R = Math.min(b.w / 2 - px, (b.h - px * 5) / 2);
  const [cx, cy] = [b.x + b.w / 2, b.y + R + px * 0.4];
  g.beginPath();
  g.ellipse(cx, cy, R, R * Math.abs(flat ?? 1), 0, 0, 2 * Math.PI);
  g.fillStyle = DEEP;
  g.fill();
  const colours = [INK, INK, INK, RED];
  for (let i = 0; i < o.count; i++) {
    let [x, y] = seen ? seen.lines[i] : [Math.cos(o.lines[i]), Math.sin(o.lines[i])];
    if (flat === null) [x, y] = [x / Math.hypot(x, y), y / Math.hypot(x, y)];
    line(g, [[cx - R * x, cy + R * y], [cx + R * x, cy - R * y]], colours[i], i === 3 ? 5 : 3.5);
    for (const s of [1, -1]) {
      const [X, Y] = [cx + s * R * x, cy - s * R * y];
      if (s === 1) ball(g, X, Y, small ? 13 : 17, colours[i]), word(g, String(i + 1), X, Y + px * 0.34, px, i === 3 ? "#fff" : DEEP, "center", 600);
      o.spots.push({ x: X, y: Y, r: 34, move: ([mx, my]) => {
        if (o.change) return;
        const want = Math.atan2(-(my - cy) * s, (mx - cx) * s);
        // No two lines may fall together.
        const free = o.lines.every((l, j) => j === i || j >= o.count || Math.abs(Math.sin(l - want)) > 0.06);
        if (free) o.lines[i] = want;
      } });
    }
  }
  ball(g, cx, cy, 6, GOLD);
  word(g, o.count === 3 ? "Nothing is left over." : `Left over: λ = ${signed(Math.abs(left) > 99 ? Math.round(left) : left.toFixed(3))}`, cx, b.y + b.h - px * 2, px * 1.25, GOLD, "center", 600);
  tip(pen, "Drag the ends of the lines", b.y + b.h - px * 0.3);
};

/** The 240 neighbours of a ball in eight dimensions, as a shadow that can be turned. */
const gosset = (pen) => {
  const { g, o, b, px, small } = pen;
  const { at, pairs } = figure();
  o.tilt ??= [0, 0];
  if (o.home) {
    o.tilt = o.tilt.map((t) => (still ? 0 : t * 0.9));
    if (Math.hypot(...o.tilt) < 1e-3) Object.assign(o, { home: false, tilt: [0, 0] });
  } else if (o.turning && !o.held && !still) o.tilt = [o.tilt[0] + 0.004, o.tilt[1] + 0.0027];
  const [c1, s1, c2, s2] = [Math.cos(o.tilt[0]), Math.sin(o.tilt[0]), Math.cos(o.tilt[1]), Math.sin(o.tilt[1])];
  const R = Math.min(b.w / 2, (b.h - px * 3.6) / 2);
  const [cx, cy] = [b.x + b.w / 2, b.y + R + px * 0.2];
  const u = R / Math.SQRT2;
  const q = at.map((x) => [cx + u * (c1 * x[0] + s1 * x[2]), cy - u * (c2 * x[1] + s2 * x[3])]);
  g.strokeStyle = INK;
  g.lineWidth = 0.6;
  g.globalAlpha = pen.alpha * (small ? 0.13 : 0.17);
  g.beginPath();
  for (const [i, j] of pairs) g.moveTo(...q[i]), g.lineTo(...q[j]);
  g.stroke();
  g.globalAlpha = pen.alpha;
  q.forEach(([x, y], i) => ball(g, x, y, small ? 2.6 : 4, at[i][2] > 0.2 ? GOLD : at[i][2] < -0.2 ? RED : INK));
  o.spots.push({ x: cx, y: cy, r: R, move: (_, d) => Object.assign(o, { home: false, turning: false, tilt: [o.tilt[0] + d[0] / R, o.tilt[1] + d[1] / R] }) });
  word(g, "240 balls round one, in eight dimensions", cx, b.y + b.h - px * 1.6, px * 1.1, INK, "center", 600);
  tip(pen, "Drag to turn", b.y + b.h - px * 0.1);
};

/** The triangle with the angles π/2, π/3, π/r on its own surface. */
const after = (pen) => {
  const { g, o, b, px } = pen;
  const R = Math.min(b.w / 2, (b.h - px * 5) / 2);
  const [cx, cy] = [b.x + b.w / 2, b.y + R + px * 0.2];
  if (o.last === 5) {
    if (!o.held && !still) o.spin[0] += 0.0025;
    sphere(pen, [2, 3, 5], cx, cy, R);
    o.spots.push({ x: cx, y: cy, r: R, move: (_, d) => (o.spin = [o.spin[0] + d[0] / R, clamp(o.spin[1] + d[1] / R, -1.5, 1.5)]) });
  } else {
    const flat = o.last === 6;
    const list = flat ? tiling(2, 3, 6, 0, 900) : tiling(2, 3, 7, -1, 2600);
    g.save();
    ball(g, cx, cy, R, PAPER);
    g.clip();
    list.forEach((t, i) => {
      t.path ??= t.at.flatMap((x, s) => {
        const y = t.at[(s + 1) % 3];
        if (flat) return [x];
        return Array.from({ length: 6 }, (_, j) => {
          const v = x.map((k, l) => mix(k, y[l], j / 6));
          const l = Math.sqrt(v[2] ** 2 - v[0] ** 2 - v[1] ** 2);
          return [v[0] / (l + v[2]), v[1] / (l + v[2])];
        });
      });
      g.beginPath();
      t.path.forEach(([x, y], j) => g[j ? "lineTo" : "moveTo"](cx + R * x * (flat ? 0.55 : 1), cy - R * y * (flat ? 0.55 : 1)));
      g.closePath();
      g.fillStyle = i === 0 ? RED : t.odd ? INK : DEEP;
      g.fill();
    });
    g.restore();
    ball(g, cx, cy, R, null, INK, 2);
  }
  const r = o.last;
  const how = { 5: "larger than 1: a sphere, and 120 triangles", 6: "exactly 1: a plane, and no end", 7: "smaller than 1: more than one parallel" }[r];
  word(g, `1/2 + 1/3 + 1/${r}`, cx, b.y + b.h - px * 2.5, px * 1.4, GOLD, "center", 600);
  word(g, how, cx, b.y + b.h - px * 0.7, px * 1.05, INK);
};

/** The list itself. */
const PLATE = [["A₇", star(1, 1, 7), "chains, of any length"], ["D₇", star(2, 2, 5), "forks, of any length"], ["E₆", star(2, 3, 3), "tetrahedron"], ["E₇", star(2, 3, 4), "cube"], ["E₈", star(2, 3, 5), "dodecahedron"]];
const plate = (pen) => {
  const { g, b, small, px } = pen;
  const row = b.h / 5;
  const u = Math.min((b.w - px * (small ? 4 : 5)) / 7.4, row * 0.52);
  PLATE.forEach(([name, net, say], i) => {
    const y = b.y + row * (i + 0.62);
    const x0 = b.x + px * (small ? 3.2 : 4.4);
    const left = Math.min(...net.at.map((q) => q[0]));
    const place = net.at.map(([X, Y]) => [x0 + u * (X - left), y + u * Y * 0.85]);
    for (const [a, z] of net.threads) line(g, [place[a], place[z]], INK, 3);
    place.forEach(([x, Y]) => ball(g, x, Y, u * 0.17, i < 2 ? INK : GOLD));
    if (i < 2) line(g, [[place.at(-1)[0] + u * 0.3, y], [place.at(-1)[0] + u * 1.1, y]], INK, 3, [2, 7]);
    word(g, name, b.x + px * 0.2, y + px * 0.4, px * 1.7, i < 2 ? INK : GOLD, "left", 600);
    word(g, say, x0 - u * 0.17, y + u * 0.17 + px * 1.25, px * 0.95, DIM, "left");
  });
};
