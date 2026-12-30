// The arc of averages: a painted ball with a cube in it, shadows, hats, an ellipse, seven numbers, the powers of two, and a tree.
// Under every picture stand the same three numbers: the smallest that has occurred, the average, and the largest.
import { $, clamp, ease, hint, mix, past, seg, still, used } from "./engine.js";

const INK = "#1B1722";
const RED = "#A3201A";
const HOT = "#D8392B";
const FACE = "Fraunces, serif";
const TAU = 2 * Math.PI;
const PAPERS = ["#F4E7DA", "#F4E7DA", "#F8D56B", "#BCE2CF", "#DACFF2", "#F7F5EF", "#BBD8F0", "#CDE3A0", "#CDE3A0"];

const blend = (a, b, t) => {
  const f = (c) => [1, 3, 5].map((i) => parseInt(c.slice(i, i + 2), 16));
  const [u, v] = [f(a), f(b)];
  return `rgb(${u.map((x, i) => Math.round(mix(x, v[i], t))).join()})`;
};
const num = (x, n = 2) => {
  const t = x.toFixed(n);
  return (Number(t) === 0 ? (0).toFixed(n) : t).replace("-", "−");
};
const label = (g, text, x, y, px, colour = INK, weight = 400, align = "center", room = Infinity) => {
  g.font = `${weight} ${px}px ${FACE}`;
  const wide = g.measureText(text).width;
  if (wide > room) g.font = `${weight} ${(px * room) / wide}px ${FACE}`;
  g.textAlign = align;
  g.textBaseline = "alphabetic";
  g.fillStyle = colour;
  g.fillText(text, x, y);
};
/** A row of pieces, centred, in which a piece in a list of its own is an exponent. */
const powers = (g, pieces, x, y, px, room) => {
  const font = (up, f) => `600 ${up ? f * 0.68 : f}px ${FACE}`;
  const wide = (f) => pieces.reduce((s, q) => ((g.font = font(Array.isArray(q), f)), s + g.measureText(String(q)).width), 0);
  const f = Math.min(px, (px * room) / wide(px));
  let at = x - wide(f) / 2;
  for (const q of pieces) {
    const up = Array.isArray(q);
    label(g, String(q), at, y - (up ? f * 0.42 : 0), up ? f * 0.68 : f, INK, 600, "left");
    at += g.measureText(String(q)).width;
  }
};
const line = (g, points, colour, width, close = false, dash = []) => {
  g.beginPath();
  points.forEach((q, i) => (i ? g.lineTo(q[0], q[1]) : g.moveTo(q[0], q[1])));
  if (close) g.closePath();
  g.setLineDash(dash);
  g.strokeStyle = colour;
  g.lineWidth = width;
  g.lineJoin = g.lineCap = "round";
  g.stroke();
  g.setLineDash([]);
};
const fill = (g, points, colour) => {
  g.beginPath();
  points.forEach((q, i) => (i ? g.lineTo(q[0], q[1]) : g.moveTo(q[0], q[1])));
  g.closePath();
  g.fillStyle = colour;
  g.fill();
};
const dot = (g, x, y, r, colour) => {
  g.beginPath();
  g.arc(x, y, r, 0, TAU);
  g.fillStyle = colour;
  g.fill();
};
const ring = (g, x, y, r, colour, width) => {
  g.beginPath();
  g.arc(x, y, r, 0, TAU);
  g.strokeStyle = colour;
  g.lineWidth = width;
  g.stroke();
};
const faded = (g, alpha, f) => {
  if (alpha <= 0.01) return;
  g.save();
  g.globalAlpha *= Math.min(1, alpha);
  f();
  g.restore();
};

// ── Turning in space, with quaternions ───────────────────────────────────────────────────────
const inner = (a, b) => a[0] * b[0] + a[1] * b[1] + a[2] * b[2];
const cross = (a, b) => [a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0]];
const after = ([a, b, c, d], [e, f, g, h]) => [a * e - b * f - c * g - d * h, a * f + b * e + c * h - d * g, a * g - b * h + c * e + d * f, a * h + b * g - c * f + d * e];
export const turn = ([a, b, c, d], [x, y, z]) => {
  const [r, s, t] = [2 * (c * z - d * y), 2 * (d * x - b * z), 2 * (b * y - c * x)];
  return [x + a * r + c * t - d * s, y + a * s + d * r - b * t, z + a * t + b * s - c * r];
};
const about = (axis, angle) => {
  const l = Math.hypot(...axis) || 1;
  return [Math.cos(angle / 2), ...axis.map((x) => (x / l) * Math.sin(angle / 2))];
};
/** A turn of which no direction is preferred. */
export const anyTurn = (chance) => {
  const [u, v, w] = [chance(), chance(), chance()];
  return [Math.sqrt(1 - u) * Math.sin(TAU * v), Math.sqrt(1 - u) * Math.cos(TAU * v), Math.sqrt(u) * Math.sin(TAU * w), Math.sqrt(u) * Math.cos(TAU * w)];
};
/** From one turn to another, on the shortest way. */
const between = (a, b, t) => {
  let c = a.reduce((s, x, i) => s + x * b[i], 0);
  const to = c < 0 ? b.map((x) => -x) : b;
  c = Math.min(1, Math.abs(c));
  const v = Math.acos(c);
  if (v < 1e-4) return to;
  return a.map((x, i) => (Math.sin((1 - t) * v) * x + Math.sin(t * v) * to[i]) / Math.sin(v));
};
const seeded = (seed) => () => {
  seed = (seed + 0x6d2b79f5) | 0;
  let t = Math.imul(seed ^ (seed >>> 15), 1 | seed);
  t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
  return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
};

// ── The painters: each a function on the ball, and red is where it is among the greatest tenth ───
const CORNERS = [...Array(8).keys()].map((i) => [i & 1 ? 1 : -1, i & 2 ? 1 : -1, i & 4 ? 1 : -1].map((x) => x / Math.sqrt(3)));
const EDGES = [...Array(8).keys()].flatMap((i) => [1, 2, 4].filter((b) => !(i & b)).map((b) => [i, i + b]));
/** Points spread evenly over the ball. */
const EVEN = [...Array(24000).keys()].map((i) => {
  const z = 1 - (2 * i + 1) / 24000;
  const a = i * Math.PI * (3 - Math.sqrt(5));
  const s = Math.sqrt(1 - z * z);
  return [s * Math.cos(a), s * Math.sin(a), z];
});
const PAINT = (() => {
  const chance = seeded(7);
  const waves = [...Array(7)].map(() => ({ k: turn(anyTurn(chance), [0, 0, 5.2]), a: chance() * TAU }));
  const spots = [...Array(17)].map(() => turn(anyTurn(chance), [0, 0, 1]));
  const pole = [0.35, 0.75, 0.56];
  return [
    (u) => waves.reduce((s, w) => s + Math.sin(inner(w.k, u) + w.a), 0),
    // A spot round each corner of one cube: this painter has foreseen one position.
    (u) => Math.max(...CORNERS.map((c) => inner(turn(START, c), u))),
    (u) => -Math.abs(inner(pole, u) - 0.25 + 0.22 * Math.sin(5 * Math.atan2(u[0], u[2]))),
    (u) => Math.max(...spots.map((c) => inner(c, u))),
  ];
})();
const START = about([1, 2.2, 0.6], 0.9);
const marks = [];
/** From which value on a painter uses red, so that it is a tenth of the ball: exactly for the eight caps, whose heights 1 − t add up to 0.2, and measured with the even points for the others. */
export const threshold = (k) => (marks[k] ??= k === 1 ? 0.975 : EVEN.map(PAINT[k]).sort((a, b) => b - a)[2400]);
export const isRed = (k, u) => PAINT[k](u) > threshold(k);
export const redCorners = (k, q) => CORNERS.filter((c) => isRed(k, turn(q, c))).length;
export { CORNERS, PAINT };

// ── Bodies in the sun: corners, faces ─────────────────────────────────────────────────────────
const boxOf = (a, b, c) => ({
  points: [...Array(8).keys()].map((i) => [i & 1 ? a / 2 : -a / 2, i & 2 ? b / 2 : -b / 2, i & 4 ? c / 2 : -c / 2]),
  faces: [[0, 1, 3, 2], [4, 5, 7, 6], [0, 1, 5, 4], [2, 3, 7, 6], [0, 2, 6, 4], [1, 3, 7, 5]],
});
const T = 1 / (2 * Math.SQRT2);
export const BODIES = [
  { name: "cube", ...boxOf(1, 1, 1), low: 1, high: Math.sqrt(3) },
  // The largest shadow of a tetrahedron is a square with one edge as its diagonal line, the smallest a triangle, whose area is that of the square divided by √2.
  { name: "tetrahedron", points: [[1, 1, 1], [1, -1, -1], [-1, 1, -1], [-1, -1, 1]].map((q) => q.map((x) => x * T * 1.5)), faces: [[0, 1, 2], [0, 1, 3], [0, 2, 3], [1, 2, 3]] },
  { name: "flat box", ...boxOf(1.3, 1.1, 0.2) },
  { name: "long box", ...boxOf(0.4, 0.4, 1.7) },
];
const areaOf = (P) => {
  const n = [0, 0, 0];
  P.forEach((p, i) => cross(p, P[(i + 1) % P.length]).forEach((x, k) => (n[k] += x / 2)));
  return n;
};
export const surface = (b) => b.faces.reduce((s, f) => s + Math.hypot(...areaOf(f.map((i) => b.points[i]))), 0);
/** The light falls along the third axis, so each face throws what is left of it there; every place is covered twice. */
export const shadowOf = (b, q) => b.faces.reduce((s, f) => s + Math.abs(areaOf(f.map((i) => turn(q, b.points[i])))[2]), 0) / 2;
const hull = (P) => {
  const S = [...P].sort((a, b) => a[0] - b[0] || a[1] - b[1]);
  const half = (S) => {
    const H = [];
    for (const p of S) {
      while (H.length > 1 && (H.at(-1)[0] - H.at(-2)[0]) * (p[1] - H.at(-2)[1]) - (H.at(-1)[1] - H.at(-2)[1]) * (p[0] - H.at(-2)[0]) <= 0) H.pop();
      H.push(p);
    }
    return H.slice(0, -1);
  };
  return [...half(S), ...half(S.reverse())];
};

// ── The maps that come back ──────────────────────────────────────────────────────────────────
export const MAPS = [
  { A: [[0, -1], [1, -1]], n: 3 },
  { A: [[1, -2], [1, -1]], n: 4 },
  { A: [[1.5, -1.75], [1, -0.5]], n: 6 },
];
export const move = (A, v) => [A[0][0] * v[0] + A[0][1] * v[1], A[1][0] * v[0] + A[1][1] * v[1]];
export const orbit = ({ A, n }, v) => {
  const out = [v];
  while (out.length < n) out.push(move(A, out.at(-1)));
  return out;
};
const square = (v) => v[0] * v[0] + v[1] * v[1];
export const kept = (m, v) => orbit(m, v).reduce((s, u) => s + square(u), 0) / m.n;
/** The ellipse of all points that are as long as v in the new sense. */
const ellipse = (m, v) => {
  const c = Math.sqrt(kept(m, v));
  return [...Array(121).keys()].map((i) => {
    const e = [Math.cos((i / 120) * TAU), Math.sin((i / 120) * TAU)];
    const s = c / Math.sqrt(kept(m, e));
    return [e[0] * s, e[1] * s];
  });
};

// ── The powers of two ────────────────────────────────────────────────────────────────────────
const ALPHA = Math.log10(2);
/** The first digit of 2 to the n; for the n of this page the place on the circle is never within 1e-7 of a border, but for 1, 2, 4 and 8. */
export const firstDigit = (n) => (n < 4 ? 2 ** n : Math.floor(10 ** ((n * ALPHA) % 1) + 1e-9));
/** The first four digits of 2 to the n, cut off and not rounded, so that the first is the one that is counted. */
export const leading = (n) => (Math.floor(10 ** ((n * ALPHA) % 1) * 1000 + 1e-7) / 1000).toFixed(3);
const DIGIT = ["#D8392B", "#E8743B", "#EFA63C", "#D9C24A", "#8DB95A", "#4FA58B", "#3E86B5", "#5563B0", "#7E4E9E"];

// ── The tree and the city ────────────────────────────────────────────────────────────────────
/** The houses up to six streets away from the chosen one: each has a place, the house on the way back, and its distance. Those at distance 6 are not drawn; only their coins come into the picture. */
const TREE = (() => {
  const out = [{ x: 0, y: 0, back: -1, far: 0, from: -1 }];
  const STEP = [[1, 0], [0, 1], [-1, 0], [0, -1]];
  const LONG = [0.5, 0.25, 0.125, 0.0625, 0.03125, 0.015625];
  for (let i = 0; i < out.length; i++) {
    const a = out[i];
    if (a.far === 6) continue;
    STEP.forEach(([x, y], k) => {
      if (a.far && (k + 2) % 4 === a.from) return;
      const l = LONG[a.far];
      out.push({ x: a.x + x * l, y: a.y + y * l, back: i, far: a.far + 1, from: k });
    });
  }
  return out;
})();
const CITY = 9;

const TRUTH = { 1: 0.8, 6: ALPHA };

export default {
  setup() {
    const o = this;
    const chance = seeded(20261226);
    Object.assign(o, {
      chance, turned: START, from: START, to: null, t0: -1e9, painter: 0, body: 0, sun: about([1, 0.4, 0.2], 0.62), sunFrom: null, sunTo: null, s0: -1e9,
      people: 7, hats: [0, 1, 2, 3, 4, 5, 6], were: [0, 1, 2, 3, 4, 5, 6], h0: -1e9, map: 0, v: [1.7, 0.5],
      list: [3, 7.5, 5, 9, 2, 6, 4], places: [0, 1, 2, 3, 4, 5, 6], wasAt: [0, 1, 2, 3, 4, 5, 6], b0: -1e9,
      n: 0, seenN: 0, steps: 0, city: false, passed: 0, c0: -1e9, tally: {}, spots: null,
      // Whether the position on show is one of the random turns that are counted. A position that somebody has chosen is not, for it would spoil the average.
      among: { 1: false, 2: false },
    });
    o.clear = (k) => (o.tally[k] = { n: 0, sum: 0, low: Infinity, high: -Infinity, bins: {} });
    [1, 2, 3].forEach(o.clear);
    o.count = (k, x) => {
      const t = o.tally[k];
      Object.assign(t, { n: t.n + 1, sum: t.sum + x, low: Math.min(t.low, x), high: Math.max(t.high, x) });
      const b = k === 2 ? Math.round(x * 40) / 40 : x;
      t.bins[b] = (t.bins[b] ?? 0) + 1;
    };
    const rounds = (n, f) => {
      for (let i = 0; i < n; i++) f();
    };
    const spin = (to) => Object.assign(o, { from: o.now(), to, t0: performance.now() });
    o.now = () => (o.to ? between(o.from, o.to, ease(clamp((performance.now() - o.t0) / (still ? 1 : 900)))) : o.turned);
    const toss = () => {
      const q = anyTurn(chance);
      o.count(1, redCorners(o.painter, q));
      return q;
    };
    o.shine = () => (o.sunTo ? between(o.sunFrom, o.sunTo, ease(clamp((performance.now() - o.s0) / (still ? 1 : 900)))) : o.sun);
    const tumble = () => {
      const q = anyTurn(chance);
      o.count(2, shadowOf(BODIES[o.body], q));
      return q;
    };
    const lie = (q) => Object.assign(o, { sunFrom: o.shine(), sunTo: q, s0: performance.now() });
    const deal = () => {
      const a = [...Array(o.people).keys()];
      for (let i = a.length - 1; i > 0; i--) {
        const j = Math.floor(chance() * (i + 1));
        [a[i], a[j]] = [a[j], a[i]];
      }
      o.count(3, a.filter((x, i) => x === i).length);
      return a;
    };
    const wear = (a) => Object.assign(o, { were: o.hats, hats: a, h0: performance.now() });
    const crowd = (n) => {
      o.people = clamp(n, 1, 12);
      const a = [...Array(o.people).keys()];
      Object.assign(o, { hats: a, were: a, h0: -1e9 });
      o.clear(3);
    };
    const act = {
      toss: () => {
        spin(toss());
        o.among[1] = true;
      },
      many: () => {
        rounds(99, toss);
        act.toss();
      },
      find: () => {
        for (let i = 0; i < 5000; i++) {
          const q = anyTurn(chance);
          if (redCorners(o.painter, q)) continue;
          o.among[1] = false;
          return spin(q);
        }
        return undefined;
      },
      painter: () => {
        o.painter = (o.painter + 1) % PAINT.length;
        o.clear(1);
        o.among[1] = false;
      },
      tumble: () => {
        lie(tumble());
        o.among[2] = true;
      },
      lots: () => {
        rounds(99, tumble);
        act.tumble();
      },
      body: () => {
        o.body = (o.body + 1) % BODIES.length;
        o.clear(2);
        o.among[2] = false;
      },
      hats: () => wear(deal()),
      often: () => {
        rounds(99, deal);
        wear(deal());
      },
      more: () => crowd(o.people + 1),
      fewer: () => crowd(o.people - 1),
      map: () => (o.map = (o.map + 1) % MAPS.length),
      shuffle: () => {
        const a = [...o.places];
        for (let i = 6; i > 0; i--) {
          const j = Math.floor(chance() * (i + 1));
          [a[i], a[j]] = [a[j], a[i]];
        }
        Object.assign(o, { wasAt: o.places, places: a, b0: performance.now() });
      },
      double: () => (o.steps = Math.min(5000, o.steps + 1)),
      run: () => (o.steps = Math.min(5000, o.steps + 1000)),
      start: () => (o.steps = o.n = 0),
      pass: () => o.pass(1),
      back: () => o.pass(0),
      city: () => Object.assign(o, { city: true, passed: 0, c0: -1e9 }),
      tree: () => Object.assign(o, { city: false, passed: 0, c0: -1e9 }),
    };
    o.pass = (to) => o.passed !== to && Object.assign(o, { passed: to, c0: performance.now() });
    o.el.addEventListener("click", (e) => act[e.target.closest?.("[data-do]")?.dataset.do]?.());

    const at = (e) => {
      const b = o.cv.getBoundingClientRect();
      return [e.clientX - b.left, e.clientY - b.top];
    };
    const inside = (q) => o.spots && q[0] > o.spots.x - 12 && q[0] < o.spots.x + o.spots.w + 12 && q[1] > o.spots.y - 10 && q[1] < o.spots.y + o.spots.h + 10;
    const station = () => Math.max(1, Math.round(o.p));
    const reach = (q) => {
      if (station() === 4) {
        const v = [clamp((q[0] - o.mid[0]) / o.unit, -3.4, 3.4), clamp((o.mid[1] - q[1]) / o.unit, -3.4, 3.4)];
        // The arrow 0 has no ellipse, so v stays a little away from the middle.
        const l = Math.hypot(...v);
        o.v = l >= 0.2 ? v : l ? v.map((x) => (x * 0.2) / l) : [0.2, 0];
      }
      if (station() === 5 && o.bar >= 0) o.list[o.bar] = clamp(Math.round(((o.floor - q[1]) / o.tall) * 2) / 2, 0, 10);
    };
    o.cv.addEventListener("pointerdown", (e) => {
      const q = at(e);
      if (!inside(q) || ![1, 2, 4, 5].includes(station())) return undefined;
      o.held = q;
      // Whoever stops a turn on its way has chosen where it stops.
      if (!still && performance.now() - (station() === 1 ? o.t0 : o.s0) < 900) o.among[station()] = false;
      if (station() === 1) Object.assign(o, { turned: o.now(), to: null });
      if (station() === 2) Object.assign(o, { sun: o.shine(), sunTo: null });
      if (station() === 5) o.bar = o.places.findIndex((p) => p === clamp(Math.floor(((q[0] - o.spots.x) / o.spots.w) * 7), 0, 6));
      reach(q);
      used[`averages${station()}`] = true;
      o.cv.setPointerCapture(e.pointerId);
      return e.preventDefault();
    });
    o.cv.addEventListener("pointermove", (e) => {
      const q = at(e);
      if (!o.held) {
        o.cv.style.cursor = !inside(q) ? "" : [1, 2].includes(station()) ? "grab" : station() === 4 ? "move" : station() === 5 ? "ns-resize" : "";
        return;
      }
      const [dx, dy] = [q[0] - o.held[0], q[1] - o.held[1]];
      const l = Math.hypot(dx, dy);
      if (l > 0 && station() < 3) o.among[station()] = false;
      if (l > 0 && station() === 1) o.turned = after(about([-dy, dx, 0].map((x, i) => (i ? x : -x)), l * 0.009), o.turned);
      if (l > 0 && station() === 2) o.sun = after(about([dy, 0, dx], l * 0.009), o.sun);
      if (station() > 2) reach(q);
      else o.held = q;
    });
    const end = () => {
      o.held = null;
    };
    o.cv.addEventListener("pointerup", end);
    o.cv.addEventListener("pointercancel", end);
    o.cv.addEventListener("touchstart", (e) => o.held && e.preventDefault(), { passive: false });
  },

  draw(p) {
    const o = this;
    const g = o.cv.getContext("2d");
    g.setTransform(o.d, 0, 0, o.d, 0, 0);
    const i = clamp(Math.floor(p), 0, 7);
    const paper = blend(PAPERS[i], PAPERS[i + 1], ease(clamp(p - i)));
    if (paper !== o.paper) (o.sheet ??= o.el.closest(".treatise") ?? $(".treatise") ?? o.el).style.setProperty("--b", (o.paper = paper));
    g.fillStyle = paper;
    g.fillRect(0, 0, o.w, o.h);
    const narrow = o.narrow;
    const px = narrow ? 14 : 18;
    const foot = narrow ? 68 : 104;
    const b = { ...o.r, h: o.r.h - foot };
    const k = clamp(Math.round(p), 0, 8);
    const place = clamp(k, 1, 7);
    if (place !== o.place) {
      Object.assign(o, { place, spots: null, since: performance.now() });
      if (place === 7) Object.assign(o, { passed: 0, c0: -1e9, city: false });
    }
    const pen = { g, o, p, b, px, narrow, paper, ms: performance.now() };
    faded(g, k < 2 ? clamp(1.6 - 2.6 * Math.max(0, p - 1)) : k > 6 ? clamp(1.6 - 2.6 * Math.max(0, 7 - p)) : clamp(1.6 - 2.6 * Math.abs(p - k)), () => {
      [ball, shadows, heads, plane, seven, circle, tree][place - 1](pen);
      gauge(pen, { x: o.r.x, y: o.r.y + o.r.h - foot, w: o.r.w, h: foot });
    });
  },
};

// ── The three numbers under every picture ────────────────────────────────────────────────────
const gauge = ({ g, o, px, narrow }, b) => {
  const { from, to, low, mean, high, says, digits = 2, true: truth, name, none } = o.gauge;
  const X = (x) => b.x + 10 + ((b.w - 20) * (x - from)) / (to - from);
  const y = b.y + b.h * 0.5;
  line(g, [[X(from), y], [X(to), y]], INK, 1.3);
  const f = narrow ? 13 : 17;
  if (truth !== undefined) {
    line(g, [[X(truth), y - 13], [X(truth), y + 13]], RED, 2, false, [3, 4]);
  }
  if (Number.isFinite(low)) {
    line(g, [[X(low), y], [X(high), y]], INK, narrow ? 5 : 7);
    dot(g, X(low), y, narrow ? 5 : 7, INK);
    dot(g, X(high), y, narrow ? 5 : 7, INK);
    const whole = (x) => (Math.abs(x - Math.round(x)) < 1e-9 ? String(Math.round(x)) : num(x, digits));
    // If the two ends are close together, their numbers stand on both sides of them.
    const near = X(high) - X(low) < f * 4;
    const [l, r] = [X(low) + (near ? -4 : 0), X(high) + (near ? 4 : 0)];
    if (low === high) label(g, whole(low), clamp(l, b.x + 12, b.x + b.w - 12), y + f + 12, f, INK, 600);
    else {
      label(g, whole(low), Math.max(l, b.x + (near ? 24 : 12)), y + f + 12, f, INK, 600, near ? "right" : "center");
      label(g, whole(high), Math.min(r, b.x + b.w - (near ? 24 : 12)), y + f + 12, f, INK, 600, near ? "left" : "center");
    }
    if (!none) {
      dot(g, X(mean), y, narrow ? 8 : 11, RED);
      label(g, `${name ?? "average"} ${num(mean, digits)}`, clamp(X(mean), b.x + 62, b.x + b.w - 62), y - (narrow ? 14 : 20), f + 2, RED, 600);
    }
  }
  if (none) label(g, none, b.x + b.w / 2, y - (narrow ? 14 : 20), f + 2, RED, 600, "center", b.w);
  if (says) label(g, says, b.x + b.w / 2, b.y + b.h + (narrow ? 8 : 4), f - 1, INK, 400, "center", b.w);
};
/** What has been counted at a station. */
const counted = (o, k, more) => {
  const t = o.tally[k];
  const what = `${k === 3 ? "" : "random "}${k === 3 ? "time" : "turn"}${t.n > 1 ? "s" : ""}`;
  const dashed = more.true !== undefined;
  const says = o.among[k] === false ? `${t.n} ${what}, without this one${dashed ? ". Dashed: the proof" : ""}` : `${t.n} ${what} so far${dashed ? ", and dashed what the proof says" : ""}`;
  return { low: t.n ? t.low : NaN, high: t.high, mean: t.n ? t.sum / t.n : NaN, ...more, says: t.n ? says : more.says };
};

// ── The painted ball ─────────────────────────────────────────────────────────────────────────
/** The near and the far half of the ball as one picture; the far paint shows through. */
const painted = (k) => {
  const S = 760;
  const c = document.createElement("canvas");
  c.width = c.height = S;
  const g = c.getContext("2d");
  const im = g.createImageData(S, S);
  for (let j = 0; j < S; j++)
    for (let i = 0; i < S; i++) {
      const [x, y] = [((i + 0.5) / S) * 2 - 1, 1 - ((j + 0.5) / S) * 2];
      const s = 1 - x * x - y * y;
      if (s <= 0) continue;
      const z = Math.sqrt(s);
      const [near, far] = [isRed(k, [x, y, z]), isRed(k, [x, y, -z])];
      const light = 0.8 + 0.2 * Math.max(0, (-0.4 * x + 0.6 * y + 0.7 * z) / 1.005);
      const c = near ? [216, 57, 43] : far ? [240, 190, 176] : [255, 250, 243];
      const a = 4 * (j * S + i);
      for (let e = 0; e < 3; e++) im.data[a + e] = c[e] * light;
      im.data[a + 3] = 255 * clamp((1 - Math.sqrt(1 - s)) * S * 0.5);
    }
  g.putImageData(im, 0, 0);
  return c;
};
const ball = ({ g, o, p, b, px, narrow }) => {
  const R = Math.min(b.w / 2, (b.h - px * 1.6) / 2) * 0.96;
  const [cx, cy] = [b.x + b.w / 2, b.y + px * 1.6 + (b.h - px * 1.6) / 2];
  o.spots = { x: cx - R, y: cy - R, w: 2 * R, h: 2 * R };
  g.imageSmoothingQuality = "high";
  g.drawImage(((o.balls ??= [])[o.painter] ??= painted(o.painter)), cx - R, cy - R, 2 * R, 2 * R);
  ring(g, cx, cy, R, INK, 1.4);
  const q = o.now();
  const P = CORNERS.map((c) => turn(q, c));
  const at = (u) => [cx + u[0] * R, cy - u[1] * R];
  const depth = ([i, j]) => P[i][2] + P[j][2];
  [...EDGES].sort((s, t) => depth(s) - depth(t)).forEach((e) => faded(g, depth(e) < -0.3 ? 0.45 : 1, () => line(g, e.map((i) => at(P[i])), INK, depth(e) < -0.3 ? 2 : 3.4)));
  let n = 0;
  P.map((u, i) => [u, i]).sort((s, t) => s[0][2] - t[0][2]).forEach(([u]) => {
    const red = isRed(o.painter, u);
    n += red;
    const r = (narrow ? 6 : 9) * (u[2] > 0 ? 1 : 0.8);
    dot(g, ...at(u), r + 3, u[2] > 0 ? "#FFFAF3" : "#E9DCD0");
    dot(g, ...at(u), r, red ? HOT : INK);
    if (red) ring(g, ...at(u), r + 6, HOT, 2.5);
  });
  label(g, n ? `${n} corner${n > 1 ? "s" : ""} on red` : "No corner on red", b.x + b.w / 2, b.y + px * 0.7, px + 2, n ? RED : INK, 600);
  o.gauge = counted(o, 1, { from: 0, to: 8, true: p > 1.3 || past(o, "eight") > 0 ? TRUTH[1] : undefined, says: "red corners, from 0 to 8" });
  if (p < 1.6) hint(g, "averages1", "Pull the cube", b.x + b.w - (narrow ? 48 : 64), b.y + b.h - 2, 1, INK, `600 ${narrow ? 15 : 18}px ${FACE}`);
};

// ── Shadows ──────────────────────────────────────────────────────────────────────────────────
const shadows = ({ g, o, p, b, px, narrow }) => {
  const body = BODIES[o.body];
  const q = o.shine();
  const P = body.points.map((u) => turn(q, u));
  const u = Math.min(b.w / 2.5, b.h / 3.05);
  const cx = b.x + b.w / 2;
  const ground = b.y + b.h - u * 0.62;
  const [c, s] = [Math.cos(0.5), Math.sin(0.5)];
  // Seen a little from above: the ground is flattened, and heights are nearly as they are.
  const at = ([x, y, z], up = 1.62) => [cx + x * u, ground - y * u * s - (z + up) * u * c];
  const flat = ([x, y]) => [cx + x * u, ground - y * u * s];
  o.spots = { x: cx - u, y: b.y, w: 2 * u, h: b.h };
  g.beginPath();
  g.ellipse(cx, ground, u * 1.2, u * 1.2 * s, 0, 0, TAU);
  g.fillStyle = "#FBE9A9";
  g.fill();
  const H = hull(P);
  // The rays that touch the body.
  H.forEach((h) => {
    const top = P.find((v) => v[0] === h[0] && v[1] === h[1]);
    line(g, [at(top), flat(h)], "rgba(27,23,34,.28)", 1.2, false, [2, 5]);
  });
  fill(g, H.map(flat), "#5A4A3A");
  const faces = body.faces.map((f) => {
    const Q = f.map((i) => P[i]);
    let n = areaOf(Q);
    const l = Math.hypot(...n);
    const mid = Q.reduce((a, v) => a.map((x, i) => x + v[i] / Q.length), [0, 0, 0]);
    if (inner(n, mid) < 0) n = n.map((x) => -x);
    return { Q, n: n.map((x) => x / l), l };
  });
  faces.filter((f) => f.n[2] * s - f.n[1] * c > 0).forEach((f) => {
    fill(g, f.Q.map((v) => at(v)), blend("#C9581F", "#FFF6DC", clamp(0.35 + 0.65 * f.n[2])));
    line(g, f.Q.map((v) => at(v)), INK, 1.8, true);
  });
  const area = shadowOf(body, q);
  label(g, `Shadow ${num(area)}`, b.x + b.w / 2, b.y + px * 0.7, px + 2, INK, 600);
  const S = surface(body);
  const truth = S / 4;
  if (p > 1.6 && past(o, "twice") > 0) label(g, `Surface ${num(S)}, a quarter ${num(truth)}`, b.x + b.w / 2, b.y + px * 2.1, px, RED, 400);
  o.gauge = counted(o, 2, { from: 0, to: 2, true: p > 2.5 || past(o, "twice") > 0 ? truth : undefined, says: "area of the shadow, from 0 to 2" });
  hint(g, "averages2", `Pull the ${body.name}`, b.x + (narrow ? 46 : 92), b.y + (narrow ? px * 2.2 : b.h * 0.34), 1, INK, `600 ${narrow ? 14 : 18}px ${FACE}`);
};

// ── Hats ─────────────────────────────────────────────────────────────────────────────────────
const COAT = ["#D8392B", "#3E86B5", "#EFA63C", "#4FA58B", "#7E4E9E", "#1B1722", "#E88BA3", "#8A6A3E", "#5563B0", "#8DB95A", "#F4F0E6", "#8C8794"];
const heads = ({ g, o, p, b, px, narrow, ms }) => {
  const n = o.people;
  const cols = n > 8 ? 4 : n > 4 ? Math.ceil(n / 2) : n;
  const rows = Math.ceil(n / cols);
  const top = px * 1.8;
  const s = Math.min(b.w / cols / 1.15, (b.h - top) / rows / 1.75, 130);
  const spot = (i) => {
    const row = Math.floor(i / cols);
    const here = Math.min(cols, n - row * cols);
    return [b.x + b.w / 2 + ((i % cols) - (here - 1) / 2) * Math.min(b.w / cols, s * 1.5), b.y + top + ((row + 0.5) * (b.h - top)) / rows];
  };
  const t = ease(clamp((ms - o.h0) / (still ? 1 : 900)));
  let own = 0;
  for (let i = 0; i < n; i++) {
    const [x, y] = spot(i);
    const right = o.hats[i] === i;
    own += right;
    if (right && t === 1) dot(g, x, y - s * 0.02, s * 0.62, "rgba(255,255,255,.6)");
    g.beginPath();
    g.moveTo(x - s * 0.36, y + s * 0.62);
    g.quadraticCurveTo(x - s * 0.36, y + s * 0.2, x, y + s * 0.2);
    g.quadraticCurveTo(x + s * 0.36, y + s * 0.2, x + s * 0.36, y + s * 0.62);
    g.closePath();
    g.fillStyle = COAT[i];
    g.fill();
    dot(g, x, y, s * 0.23, "#F3D3B5");
    [-1, 1].forEach((d) => dot(g, x + d * s * 0.08, y + s * 0.02, s * 0.022, INK));
    g.beginPath();
    g.arc(x, y + s * 0.07, s * 0.075, 0.2, Math.PI - 0.2);
    g.strokeStyle = INK;
    g.lineWidth = Math.max(1.2, s * 0.018);
    if (right && t === 1) g.stroke();
    else line(g, [[x - s * 0.05, y + s * 0.12], [x + s * 0.05, y + s * 0.12]], INK, Math.max(1.2, s * 0.018));
  }
  // Each hat goes from the head on which it was to the head on which it is.
  for (let hat = 0; hat < n; hat++) {
    const [u, v] = [spot(Math.max(0, o.were.indexOf(hat))), spot(o.hats.indexOf(hat))];
    const lift = Math.sin(Math.PI * t) * s * 0.5 * (u[0] === v[0] && u[1] === v[1] ? 0.3 : 1);
    const [x, y] = [mix(u[0], v[0], t), mix(u[1], v[1], t) - s * 0.16 - lift];
    g.fillStyle = COAT[hat];
    g.beginPath();
    g.ellipse(x, y, s * 0.36, s * 0.06, 0, 0, TAU);
    g.fill();
    g.beginPath();
    g.roundRect(x - s * 0.2, y - s * 0.3, s * 0.4, s * 0.3, [s * 0.1, s * 0.1, 0, 0]);
    g.fill();
    g.fillStyle = "rgba(255,255,255,.55)";
    g.fillRect(x - s * 0.2, y - s * 0.09, s * 0.4, s * 0.045);
  }
  label(g, t < 1 ? "…" : `${own} with the right hat`, b.x + b.w / 2, b.y + px * 0.7, px + 2, own ? INK : RED, 600);
  o.gauge = counted(o, 3, { from: 0, to: Math.max(n, 2), true: p > 3.5 || past(o, "own") > 0 ? 1 : undefined, says: n > 1 ? `right hats, from 0 to ${n}` : "right hats: one person always gets their own" });
};

// ── An ellipse ───────────────────────────────────────────────────────────────────────────────
const plane = ({ g, o, p, b, px, narrow }) => {
  const m = MAPS[o.map];
  const V = orbit(m, o.v);
  const E = ellipse(m, o.v);
  const show = p > 4.5 ? 1 : seg(past(o, "mean"), -60, 60);
  const top = px * 1.7;
  // So far that everything the reader can reach stays in the picture.
  const reach = Math.max(2.4, ...V.flat().map((x) => Math.abs(x) * 1.12), ...E.flat().map((x) => Math.abs(x) * 1.06 * show));
  o.reach = o.held ? Math.max(o.reach ?? 0, reach) : still ? reach : mix(o.reach ?? reach, reach, 0.12);
  const u = Math.min(b.w, b.h - top) / 2 / o.reach;
  const mid = [b.x + b.w / 2, b.y + top + (b.h - top) / 2];
  Object.assign(o, { mid, unit: u, spots: { ...b } });
  const at = (v) => [mid[0] + v[0] * u, mid[1] - v[1] * u];
  const wide = b.w / 2 / u;
  const high = (b.h - top) / 2 / u;
  for (let i = -Math.floor(wide); i <= wide; i++) line(g, [at([i, -high]), at([i, high])], i ? "rgba(27,23,34,.13)" : "rgba(27,23,34,.5)", 1);
  for (let i = -Math.floor(high); i <= high; i++) line(g, [at([-wide, i]), at([wide, i])], i ? "rgba(27,23,34,.13)" : "rgba(27,23,34,.5)", 1);
  // The circle on which a turn would leave v.
  faded(g, 1 - 0.75 * show, () => {
    ring(g, ...mid, Math.sqrt(square(o.v)) * u, INK, 1.4);
  });
  faded(g, show, () => line(g, E.map(at), RED, narrow ? 3 : 4, true));
  V.forEach((v, i) => {
    const w = V[(i + 1) % V.length];
    line(g, [at(v), at(w)], "rgba(27,23,34,.4)", 1.4, false, [4, 5]);
    line(g, [mid, at(v)], i ? INK : HOT, i ? 2 : 3.4);
    dot(g, ...at(v), i ? 6 : narrow ? 9 : 11, i ? INK : HOT);
    const l = Math.hypot(...v) || 1;
    const q = at([v[0] + (v[0] / l) * (20 / u), v[1] + (v[1] / l) * (20 / u)]);
    label(g, i ? `A${["", "", "²", "³", "⁴", "⁵"][i]}v` : "v", q[0], q[1] + 6, px, i ? INK : HOT, 600);
  });
  const L = V.map(square);
  const say = (x) => String(x).replace("-", "−");
  label(g, `A(x, y) = (${o.map === 0 ? "−y, x − y" : o.map === 1 ? "x − 2y, x − y" : "3⁄2 x − 7⁄4 y, x − ½ y"}), back after ${say(m.n)} times`, b.x + b.w / 2, b.y + px * 0.7, px, INK, 600, "center", b.w);
  o.gauge = { from: 0, to: Math.max(4, ...L) * 1.15, low: Math.min(...L), high: Math.max(...L), mean: kept(m, o.v), says: `the squares of the ${m.n} lengths` };
  hint(g, "averages4", "Pull v", at(o.v)[0], at(o.v)[1] + (narrow ? 30 : 36), 1, INK, `600 ${narrow ? 14 : 18}px ${FACE}`);
};

// ── Seven numbers ────────────────────────────────────────────────────────────────────────────
const seven = ({ g, o, b, px, narrow, paper, ms }) => {
  const top = px * 2.4;
  const tall = (b.h - top - 6) / 10;
  const floor = b.y + b.h - 2;
  const W = b.w / 7;
  Object.assign(o, { floor, tall, spots: { ...b } });
  const t = ease(clamp((ms - o.b0) / (still ? 1 : 900)));
  const mean = o.list.reduce((s, x) => s + x, 0) / 7;
  o.list.forEach((x, i) => {
    const at = b.x + (mix(o.wasAt[i], o.places[i], t) + 0.14) * W;
    g.fillStyle = DIGIT[i];
    g.beginPath();
    g.roundRect(at, floor - x * tall, W * 0.72, Math.max(3, x * tall), 4);
    g.fill();
  });
  line(g, [[b.x, floor], [b.x + b.w, floor]], INK, 1.4);
  line(g, [[b.x, floor - mean * tall], [b.x + b.w, floor - mean * tall]], RED, 3);
  o.list.forEach((x, i) => {
    const at = b.x + (mix(o.wasAt[i], o.places[i], t) + 0.5) * W;
    g.font = `600 ${px}px ${FACE}`;
    g.textAlign = "center";
    g.strokeStyle = paper;
    g.lineWidth = 6;
    g.strokeText(String(x), at, floor - x * tall - 9);
    label(g, String(x), at, floor - x * tall - 9, px, INK, 600);
  });
  o.gauge = { from: 0, to: 10, low: Math.min(...o.list), high: Math.max(...o.list), mean, says: "seven numbers from 0 to 10" };
  hint(g, "averages5", "Pull at the bars", b.x + b.w / 2, b.y + px, 1, INK, `600 ${narrow ? 14 : 18}px ${FACE}`);
};

// ── The first digit ──────────────────────────────────────────────────────────────────────────
const circle = ({ g, o, b, px, narrow }) => {
  const goal = o.steps;
  o.n = still ? goal : o.n < goal ? Math.min(goal, o.n + Math.max(goal - o.n > 1 ? 0.25 : 0.06, (goal - o.n) * 0.03)) : goal;
  const n = Math.floor(o.n);
  const part = ease(o.n - n);
  const side = narrow ? b.w * 0.4 : b.w * 0.36;
  const R = Math.min((b.w - side) / 2 - 34, (b.h - px * 2) / 2 - 8);
  const [cx, cy] = [b.x + R + (narrow ? 22 : 30), b.y + px * 1.6 + (b.h - px * 1.6) / 2];
  const at = (t, r = R) => [cx + r * Math.sin(TAU * t), cy - r * Math.cos(TAU * t)];
  for (let d = 1; d <= 9; d++) {
    const [u, v] = [Math.log10(d), Math.log10(d + 1)];
    g.beginPath();
    g.arc(cx, cy, R, TAU * u - Math.PI / 2, TAU * v - Math.PI / 2);
    g.strokeStyle = DIGIT[d - 1];
    g.lineWidth = narrow ? 14 : 24;
    g.lineCap = "butt";
    g.stroke();
    label(g, String(d), at((u + v) / 2, R + (narrow ? 17 : 27))[0], at((u + v) / 2, R + (narrow ? 17 : 27))[1] + 5, narrow ? 13 : 18, INK, 600);
  }
  // Where the point has been: a mark for each step, inside the ring.
  const seen = Math.min(n, 1200);
  for (let i = 0; i <= seen; i++) {
    const t = (i * ALPHA) % 1;
    const r = R - (narrow ? 13 : 22);
    line(g, [at(t, r), at(t, r - (narrow ? 7 : 11))], "rgba(27,23,34,.55)", 1);
  }
  const here = o.n * 1 === n ? n * ALPHA : (n + part) * ALPHA;
  if (n < 40) line(g, [at(n * ALPHA), at((n + 1) * ALPHA)], INK, 1.4, false, [4, 5]);
  dot(g, ...at(here % 1), narrow ? 8 : 12, "#fff");
  dot(g, ...at(here % 1), narrow ? 6 : 9, INK);
  const big = n < 50 ? [` = ${(2 ** n).toLocaleString("en").replaceAll(",", " ")}`] : [` = ${leading(n)}… · 10`, [Math.floor(n * ALPHA)]];
  powers(g, ["2", [n], ...big], b.x + b.w / 2, b.y + px * 0.7, px + 2, b.w);
  // How often each digit was the first, beside the length of its arc.
  if (o.counted?.n !== n) {
    const many = Array(10).fill(0);
    for (let i = 0; i <= n; i++) many[firstDigit(i)]++;
    o.counted = { n, many };
  }
  const x = b.x + b.w - side + (narrow ? 22 : 36);
  const w = b.x + b.w - x - (narrow ? 4 : 10);
  const H = (b.h - px * 2.4) / 9;
  // Bars and marks have one scale, on which the longest bar has room.
  const full = Math.max(0.45, ...o.counted.many.map((q) => q / (n + 1)));
  for (let d = 1; d <= 9; d++) {
    const y = b.y + px * 2.2 + (d - 1) * H;
    const share = o.counted.many[d] / (n + 1);
    const long = Math.log10(1 + 1 / d);
    label(g, String(d), x - 9, y + H * 0.55, narrow ? 13 : 17, INK, 600, "right");
    g.fillStyle = DIGIT[d - 1];
    g.fillRect(x, y + H * 0.16, (w * share) / full, H * 0.52);
    line(g, [[x + (w * long) / full, y + H * 0.08], [x + (w * long) / full, y + H * 0.76]], INK, 2);
  }
  const mean = o.counted.many[1] / (n + 1);
  o.gauge = { from: 0, to: 1, low: n ? 0 : 1, high: 1, mean, digits: 3, true: TRUTH[6], name: "share", says: `1 if the first digit is a 1, and 0 if not, in ${(n + 1).toLocaleString("en").replaceAll(",", " ")} powers` };
};

// ── The tree ─────────────────────────────────────────────────────────────────────────────────
/** Where the coin of a house in the city goes: one street towards the middle, along the longer of the two ways. */
const inward = (i, j) => (!i && !j ? [0, 0] : Math.abs(i) >= Math.abs(j) ? [i - Math.sign(i), j] : [i, j - Math.sign(j)]);
export const cityAfter = (i, j) => {
  let n = 0;
  for (let a = i - 1; a <= i + 1; a++) for (let c = j - 1; c <= j + 1; c++) {
    const [u, v] = inward(a, c);
    n += u === i && v === j;
  }
  return n;
};
const coin = (g, x, y, r) => {
  dot(g, x, y, r, INK);
  dot(g, x, y, r * 0.82, "#F2B632");
};
const tree = ({ g, o, p, b, px, narrow, ms }) => {
  if (!o.told && past(o, "rich") > 0) {
    o.told = true;
    o.pass(1);
  }
  const t = ease(clamp((ms - o.c0) / (still ? 1 : 1300)));
  const m = o.passed ? t : 1 - t;
  const top = px * 1.8;
  const mid = [b.x + b.w / 2, b.y + top + (b.h - top) / 2];
  const u = Math.min(b.w * 0.5, (b.h - top) * 0.5) * 1.02;
  const settled = t === 1;
  let low = 1;
  let high = 1;
  if (o.city) {
    const s = (Math.min(b.w, b.h - top) * 1.0) / CITY;
    const e = (CITY - 1) / 2;
    const at = (i, j) => [mid[0] + i * s, mid[1] + j * s];
    g.save();
    g.beginPath();
    g.rect(mid[0] - (e + 0.5) * s, mid[1] - (e + 0.5) * s, CITY * s, CITY * s);
    g.clip();
    for (let i = -e; i <= e; i++) {
      line(g, [at(i, -e - 1), at(i, e + 1)], "rgba(27,23,34,.35)", 1.2);
      line(g, [at(-e - 1, i), at(e + 1, i)], "rgba(27,23,34,.35)", 1.2);
    }
    const all = [...Array(CITY + 2).keys()].flatMap((i) => [...Array(CITY + 2).keys()].map((j) => [i - e - 1, j - e - 1]));
    all.forEach(([i, j]) => {
      const q = at(i, j);
      g.fillStyle = i || j ? "#6F8440" : RED;
      g.fillRect(q[0] - s * 0.19, q[1] - s * 0.19, s * 0.38, s * 0.38);
    });
    // Coins that end in one house lie side by side: each keeps a little of the way on which it came.
    all.forEach(([i, j]) => {
      const [a, c] = inward(i, j);
      const q = at(mix(i, a + (i - a) * 0.13, m), mix(j, c + (j - c) * 0.13, m));
      coin(g, q[0], q[1], s * mix(0.13, 0.1, m));
    });
    if (settled)
      all.forEach(([i, j]) => {
        const n = o.passed ? cityAfter(i, j) : 1;
        if (Math.max(Math.abs(i), Math.abs(j)) > e) return;
        low = Math.min(low, n);
        high = Math.max(high, n);
        label(g, String(n), at(i, j)[0] + s * 0.33, at(i, j)[1] - s * 0.24, narrow ? 12 : 17, n > 1 ? RED : INK, 600);
      });
    g.restore();
    label(g, o.passed && settled ? "Some have more now, and most still have one" : "One coin in each house", b.x + b.w / 2, b.y + px * 0.7, px + 1, INK, 600, "center", b.w);
  } else {
    const at = (a) => [mid[0] + a.x * u, mid[1] - a.y * u];
    TREE.forEach((a) => a.far && a.far < 6 && line(g, [at(a), at(TREE[a.back])], "rgba(27,23,34,.6)", [0, 5, 3.4, 2.2, 1.4, 1][a.far]));
    const size = (far) => u * [0.058, 0.05, 0.036, 0.022, 0.0125, 0.007, 0.004][far];
    TREE.forEach((a, i) => {
      if (a.far > 5) return;
      const r = size(a.far);
      g.fillStyle = i ? "#6F8440" : RED;
      const [x, y] = at(a);
      g.fillRect(x - r, y - r, 2 * r, 2 * r);
    });
    // The coins: in each house one, and then those that came from its neighbours, side by side.
    const seats = [[-0.62, 0.5], [0.62, 0.5], [0, -0.55], [0, 0.5]];
    const turnOf = {};
    TREE.forEach((a) => {
      const r = size(a.far);
      const [x, y] = at(a);
      if (!a.far) return coin(g, x, mix(y, y + r * 0.1, m), r * 0.6);
      const home = at(TREE[a.back]);
      const k = (turnOf[a.back] = (turnOf[a.back] ?? -1) + 1);
      const R = size(a.far - 1);
      const goal = a.back ? [home[0] + seats[k][0] * R, home[1] + seats[k][1] * R] : [home[0] + [1.15, 0, -1.15, 0][k] * R, home[1] + [0, -1.15, 0, 1.15][k] * R];
      // A coin from outside the picture appears on its way.
      return faded(g, a.far > 5 ? m : 1, () => coin(g, mix(x, goal[0], m), mix(y, goal[1], m), mix(r * 0.6, R * 0.5, m)));
    });
    if (settled)
      TREE.forEach((a) => {
        if (a.far > (narrow ? 1 : 2)) return;
        const n = o.passed ? (a.far ? 3 : 5) : 1;
        const [x, y] = at(a);
        const e = size(a.far);
        label(g, String(n), x + e * 1.9, y - e * 1.4, [px + 8, px + 5, px][a.far], RED, 600);
      });
    if (o.passed && settled) [low, high] = [3, 5];
    label(g, o.passed && settled ? "Three coins in each house, and five in the red one" : "One coin in each house", b.x + b.w / 2, b.y + px * 0.7, px + 1, INK, 600, "center", b.w);
  }
  o.gauge = { from: 0, to: 6, low, high, mean: 1, none: !o.city && o.passed && settled ? "an average would have to be 1, and at least 3" : low === high ? "coins in a house" : `coins in a house, from ${low} to ${high}` };
};
