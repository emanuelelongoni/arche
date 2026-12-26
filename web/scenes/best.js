// Two sides that come nearer to each other until they meet: dominoes and marks, a way and a height, water and a border,
// currents and voltages, a rope and a wall, two players. One net serves four times, and the paper changes with the subject.
import { $, clamp, ease, hint, mix, past, still, used } from "./engine.js";

const INK = "#17171F";
const LOW = "#C2142F";
const HIGH = "#1746C9";
const FACE = "Newsreader, serif";
const TAU = 2 * Math.PI;
const PAPERS = ["#F3E6CC", "#F3E6CC", "#CFE4F1", "#A9DBD3", "#F6F2EA", "#FFD75E", "#CBE09B", "#F9C4CE", "#DCD3EC"];
const rgb = (c) => [1, 3, 5].map((i) => parseInt(c.slice(i, i + 2), 16));
const blend = (a, b, t) => `rgb(${rgb(a).map((v, i) => Math.round(mix(v, rgb(b)[i], t))).join()})`;

// ── Dominoes ─────────────────────────────────────────────────────────────────────────────────
const BOARD = ["##.###", "######", "#.#..#", "###.##", "###.##"];
export const SQUARES = BOARD.flatMap((row, r) => [...row].flatMap((c, k) => (c === "#" ? [r * 6 + k] : [])));
const dark = (s) => (Math.floor(s / 6) + (s % 6)) % 2 === 0;
export const beside = (s) =>
  [s % 6 ? s - 1 : -1, s % 6 < 5 ? s + 1 : -1, s - 6, s + 6].filter((t) => SQUARES.includes(t));
/** Walks from the bare dark squares. Gives a way on which one more domino can be laid, or the marks that show that there is none. */
export const look = (mate) => {
  const from = new Map(SQUARES.filter((s) => dark(s) && !mate.has(s)).map((s) => [s, null]));
  const line = [...from.keys()];
  for (const s of line)
    for (const t of beside(s)) {
      if (from.has(t)) continue;
      from.set(t, s);
      if (!mate.has(t)) {
        const way = [t];
        while (from.get(way[0]) !== null) way.unshift(from.get(way[0]));
        return { way };
      }
      from.set(mate.get(t), t);
      line.push(mate.get(t));
    }
  return { marks: SQUARES.filter((s) => dark(s) !== from.has(s)) };
};
export const swap = (mate, way) => {
  for (let i = 0; i < way.length; i += 2) {
    mate.set(way[i], way[i + 1]);
    mate.set(way[i + 1], way[i]);
  }
};

// ── The net ──────────────────────────────────────────────────────────────────────────────────
const PLACE = { A: [0, 2], C: [1.6, 0.4], D: [1.5, 3.4], E: [3, 1.9], F: [4.5, 0.4], G: [4.4, 3.5], B: [6, 2] };
export const KNOTS = Object.keys(PLACE);
export const THREADS = [["A", "C", 2], ["A", "D", 6], ["C", "E", 2], ["D", "E", 4], ["C", "F", 5], ["E", "F", 1], ["E", "G", 3], ["D", "G", 6], ["F", "B", 6], ["G", "B", 2]];
/** The four loops: numbers of threads, with a sign for the direction. */
const LOOPS = [[[0, 1], [2, 1], [3, -1], [1, -1]], [[4, 1], [5, -1], [2, -1]], [[3, 1], [6, 1], [7, -1]], [[5, 1], [8, 1], [9, -1], [6, -1]]];
const INNER = ["C", "D", "E", "F", "G"];
export const depths = (() => {
  const d = Object.fromEntries(KNOTS.map((k) => [k, k === "A" ? 0 : Infinity]));
  for (let i = 0; i < 7; i++) for (const [a, b, l] of THREADS) [d[a], d[b]] = [Math.min(d[a], d[b] + l), Math.min(d[b], d[a] + l)];
  return d;
})();
/** One step of the proof: a way on which more can flow, or the knots that were reached. */
export const push = (flow) => {
  const from = new Map([["A", null]]);
  for (const k of from.keys())
    THREADS.forEach(([a, b, w], i) => {
      for (const [u, v, s] of [[a, b, 1], [b, a, -1]]) if (u === k && !from.has(v) && s * flow[i] < w) from.set(v, [u, i, s]);
    });
  if (!from.has("B")) return { side: new Set(from.keys()) };
  const way = [];
  for (let k = "B"; from.get(k); k = from.get(k)[0]) way.unshift(from.get(k));
  const more = Math.min(...way.map(([, i, s]) => THREADS[i][2] - s * flow[i]));
  for (const [, i, s] of way) flow[i] += s * more;
  return { way: way.map((q) => q[1]), more };
};
const out = (flow, k) => THREADS.reduce((n, [a, b], i) => n + (a === k ? flow[i] : b === k ? -flow[i] : 0), 0);
export const width = (side) => THREADS.reduce((n, [a, b, w]) => n + (side.has(a) !== side.has(b) ? w : 0), 0);
export const power = (v) => THREADS.reduce((n, [a, b, w]) => n + w * (v[a] - v[b]) ** 2, 0);
export const loss = (f) => THREADS.reduce((n, [, , w], i) => n + f[i] ** 2 / w, 0);
export const settleKnot = (v, k) => {
  let [n, d] = [0, 0];
  for (const [a, b, w] of THREADS) if (a === k || b === k) [n, d] = [n + w * v[a === k ? b : a], d + w];
  v[k] = n / d;
};
export const settleLoop = (f, loop) => {
  const x = LOOPS[loop].reduce((n, [i, s]) => n + (s * f[i]) / THREADS[i][2], 0) / LOOPS[loop].reduce((n, [i]) => n + 1 / THREADS[i][2], 0);
  for (const [i, s] of LOOPS[loop]) f[i] -= s * x;
};
const stirred = () => ({ volts: { A: 1, B: 0, C: 0.35, D: 0.15, E: 0.9, F: 0.7, G: 0.65 }, current: [1, 0, 1, 0, 0, 0, 1, 0, 0, 1] });

// ── The garden, and the table ────────────────────────────────────────────────────────────────
const GARDEN = [[4.6, 2.3], [6.7, 0.9], [8.9, 1.6], [9.5, 4.3], [8.1, 6.7], [5.9, 6.4], [4.4, 4.5]];
const dot2 = (a, b) => a[0] * b[0] + a[1] * b[1];
const less = (a, b) => [a[0] - b[0], a[1] - b[1]];
const onSegment = (p, a, b) => {
  const d = less(b, a);
  const t = clamp(dot2(less(p, a), d) / (dot2(d, d) || 1));
  return [a[0] + t * d[0], a[1] + t * d[1]];
};
/** The point of a convex polygon, whose corners go round in one direction, that is nearest to p. */
export const nearest = (p, shape) => {
  const n = shape.length;
  const turn = shape.map((a, i) => {
    const [u, v] = [less(shape[(i + 1) % n], a), less(p, a)];
    return u[0] * v[1] - u[1] * v[0];
  });
  if (n > 2 && (turn.every((t) => t >= 0) || turn.every((t) => t <= 0))) return p;
  return shape.map((a, i) => onSegment(p, a, shape[(i + 1) % n])).reduce((m, q) => (Math.hypot(...less(q, p)) < Math.hypot(...less(m, p)) ? q : m));
};
const hull = (points) => {
  const s = [...points].sort((a, b) => a[0] - b[0] || a[1] - b[1]);
  const half = (l) => {
    const h = [];
    for (const q of l) {
      while (h.length > 1 && (h.at(-1)[0] - h.at(-2)[0]) * (q[1] - h.at(-2)[1]) <= (h.at(-1)[1] - h.at(-2)[1]) * (q[0] - h.at(-2)[0])) h.pop();
      h.push(q);
    }
    return h.slice(0, -1);
  };
  return [...half(s), ...half(s.reverse())];
};
const TABLES = [[[4, -2], [-1, 3], [3, 4], [2, 1]], [[-2, 4], [1, 0], [4, 1], [3, 3]], [[3, -1], [0, 2], [-2, 4], [4, 4]], [[2, 1], [4, -1], [3, 4], [2, 3]]];
/** What a mixture of the rows is good for; `s` is the share of the first. */
export const sure = (table, s) => Math.min(...table.map((c) => s * c[0] + (1 - s) * c[1]));
/** What the best one is good for, from the corners at which the smallest line changes. */
export const value = (table) => sure(table, fairest(table));
const fairest = (table) => {
  const at = [0, 1];
  for (const a of table) for (const b of table) {
    const d = a[0] - a[1] - b[0] + b[1];
    if (d) at.push(clamp((b[1] - a[1]) / d));
  }
  return at.reduce((m, s) => (sure(table, s) > sure(table, m) ? s : m));
};

/** My best mixture: the point of the shape whose larger coordinate is smallest. It is a corner, or lies on the diagonal. */
export const holding = (shape) => {
  const at = [...shape];
  shape.forEach((a, i) => {
    const b = shape[(i + 1) % shape.length];
    const [u, v] = [a[0] - a[1], b[0] - b[1]];
    if (u * v < 0) at.push([0, 1].map((c) => a[c] + ((b[c] - a[c]) * u) / (u - v)));
  });
  return at.reduce((m, q) => (Math.max(...q) < Math.max(...m) ? q : m));
};

export default {
  setup() {
    const o = this;
    Object.assign(o, {
      mate: new Map(), marks: null, way: null, filling: false, told: false,
      walk: ["A"], hang: 0, lifted: false, hung: false,
      flow: THREADS.map(() => 0), side: new Set(["A"]), sent: null,
      slope: null, heights: { A: 9, B: 0, C: 8, D: 3, E: 5, F: 7, G: 1 },
      ...stirred(), settling: 0,
      stand: [1.5, 5.9], end: [7, 3.4], turn: 0.3,
      table: 0, mine: [2.4, 2.2], share: 0.25,
      halves: false,
      low: null, high: null, station: -1, held: null, spots: [], k: 0,
    });
    const full = THREADS.map(() => 0);
    while (push(full).way);
    o.slope = full;
    const act = {
      more: () => o.more(),
      bare: () => Object.assign(o, { mate: new Map(), marks: null, way: null, filling: false, told: true }),
      lift: () => Object.assign(o, { lifted: true, since: performance.now() }),
      lay: () => Object.assign(o, { lifted: false, since: performance.now() }),
      back: () => (o.walk = ["A"]),
      pump: () => {
        const r = push(o.flow);
        if (r.side) o.side = r.side;
        o.sent = r.way ? { way: r.way, more: r.more, when: performance.now() } : null;
      },
      empty: () => Object.assign(o, { flow: THREADS.map(() => 0), side: new Set(["A"]), sent: null }),
      other: () => {
        o.slope = full.slice();
        for (const loop of LOOPS) {
          const n = Math.floor(Math.random() * 5) - 2;
          for (const [i, s] of loop) o.slope[i] += s * n;
        }
      },
      settle: () => (o.settling = 90),
      stir: () => {
        Object.assign(o, stirred(), { settling: 0 });
        for (const k of INNER) o.volts[k] = Math.round(Math.random() * 100) / 100;
        for (const loop of LOOPS) {
          const n = Math.random() * 1.2 - 0.6;
          for (const [i, s] of loop) o.current[i] += s * n;
        }
      },
      deal: () => {
        o.table = (o.table + 1) % TABLES.length;
        o.mine = nearest(o.mine, hull(TABLES[o.table]));
      },
      halves: () => (o.halves = true),
      wholes: () => (o.halves = false),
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
      const s = near(at(e));
      if (!s) return;
      used[`best${o.k}`] = 1;
      s.act?.(at(e));
      if (!s.move) return;
      o.held = s;
      o.cv.setPointerCapture(e.pointerId);
      e.preventDefault();
    });
    o.cv.addEventListener("pointermove", (e) => {
      if (o.held) o.held.move(at(e));
      else o.cv.style.cursor = near(at(e)) ? "pointer" : "";
    });
    for (const n of ["pointerup", "pointercancel"]) o.cv.addEventListener(n, () => (o.held = null));
    o.cv.addEventListener("touchstart", (e) => {
      if (o.held) e.preventDefault();
    }, { passive: false });
  },

  /** Looks for one more domino. The way is shown before the dominoes on it are taken up. */
  more() {
    const o = this;
    if (o.way) return;
    const r = look(o.mate);
    if (r.marks) o.marks = r.marks;
    else Object.assign(o, { marks: null, way: { squares: r.way, when: performance.now() } });
  },

  draw(p) {
    const o = this;
    const g = o.cv.getContext("2d");
    const scale = o.cv.width / o.w;
    g.setTransform(scale, 0, 0, scale, 0, 0);
    const i = clamp(Math.floor(p), 0, 7);
    const paper = blend(PAPERS[i], PAPERS[i + 1], ease(clamp(p - i)));
    if (paper !== o.paper) (o.sheet ??= o.el.closest(".treatise") ?? $(".treatise") ?? o.el).style.setProperty("--b", (o.paper = paper));
    g.fillStyle = paper;
    g.fillRect(0, 0, o.w, o.h);
    o.k = clamp(Math.round(p), 0, 8);
    o.spots = [];
    const small = o.narrow;
    const px = small ? 15 : 20;
    const pen = { g, o, small, px, paper, now: performance.now(), b: { ...o.r, h: o.r.h - px * 3.1 } };
    const station = Math.max(1, o.k);
    if (station !== o.station) Object.assign(o, { station, low: null, high: null });
    const alpha = clamp(1.6 - 2.6 * Math.abs(p - o.k));
    pen.alpha = o.k < 2 ? clamp(1.6 - 2.6 * Math.max(0, p - 1)) : alpha;
    o.live(pen);
    if (p > 1.4 && p < 5.6) net(pen, p);
    g.globalAlpha = pen.alpha;
    [board, board, null, null, null, null, wall, players, corner][o.k]?.(pen);
    g.globalAlpha = 1;
  },

  /** What goes on by itself. */
  live(pen) {
    const o = this;
    const { now } = pen;
    if (o.way && now - o.way.when > (still ? 60 : o.filling ? 330 : 900)) {
      swap(o.mate, o.way.squares);
      o.way = null;
      if (o.filling) o.more();
    }
    if (o.k === 1 && !o.told && past(o, "marks") > 0) {
      Object.assign(o, { told: true, filling: true });
      o.more();
    }
    if (o.k === 2 && !o.hung && past(o, "hang") > 0) Object.assign(o, { hung: true, lifted: true, since: now });
    const t = clamp((now - (o.since ?? -1e6)) / 1500);
    const fall = still || t >= 1 ? 1 : 1 - Math.exp(-6 * t) * Math.cos(11 * t) * (1 - t);
    o.hang = o.lifted ? fall : 1 - ease(t);
    if (o.settling && (o.tick = (o.tick ?? 0) + 1) % 3 === 0) {
      const n = 90 - o.settling--;
      settleKnot(o.volts, INNER[n % 5]);
      settleLoop(o.current, n % 4);
    }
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
/** Rounded, for `dir` -1 downwards and for 1 upwards, so that a bound stays a bound. */
const bound = (v, dir) => {
  const r = Math.round(v * 1000) / 1000;
  return show(Math.abs(r - v) < 1e-9 ? r : (dir < 0 ? Math.floor(v * 1000) : Math.ceil(v * 1000)) / 1000);
};
const show = (v) => (Math.abs(v - Math.round(v)) < 5e-4 ? String(Math.round(v)) : v.toFixed(3)).replace("-", "−");
const tip = (pen, text, y = pen.b.y - pen.px * 0.3) => hint(pen.g, `best${pen.o.k}`, text, pen.b.x + pen.b.w / 2, y, 1, INK, `600 ${pen.px}px ${FACE}`);

/** The two sides: red comes from the left and blue from the right. This stands under every picture. */
const meter = (pen, low, high, from, to, lowText, highText) => {
  const { g, o, b, px, small } = pen;
  const y = b.y + b.h + px * 2.6;
  const X = (v) => b.x + b.w * clamp((v - from) / (to - from), 0.01, 0.99);
  const go = (key, v) => {
    if (v === null) return (o[key] = null);
    return (o[key] = o[key] === null || still ? v : Math.abs(o[key] - v) < 1e-4 ? v : mix(o[key], v, 0.18));
  };
  const [l, h] = [go("low", low), go("high", high)];
  line(g, [[b.x, y], [b.x + b.w, y]], "rgba(23,23,31,.25)", 2, [2, 5]);
  const thick = small ? 8 : 11;
  if (l !== null) line(g, [[b.x, y], [X(l), y]], LOW, thick);
  if (h !== null) line(g, [[X(h), y], [b.x + b.w, y]], HIGH, thick);
  // A number beyond the end of the scale: the bar is cut there.
  if (h !== null && h > to) {
    const end = b.x + b.w;
    line(g, [[end - thick * 5, y], [end, y]], HIGH, thick);
    for (const d of [2, 3]) line(g, [[end - thick * d - 4, y + thick * 0.8], [end - thick * d + 4, y - thick * 0.8]], pen.paper, 3);
  }
  const met = low !== null && high !== null && Math.abs(low - high) < 1e-6;
  const said = (v, dir) => (met && Math.abs(show(v).replace("−", "-") - v) > 1e-9 ? ` ≈ ${show(v)}` : `: ${bound(v, dir)}`);
  if (met && Math.abs(l - h) < 0.02 * (to - from)) ball(g, X(low), y, thick * 1.05, "#fff", INK, 3);
  const texts = [lowText + (low === null ? ": ?" : said(low, -1)), highText + (high === null ? ": ?" : said(high, 1))];
  g.font = `600 ${px}px ${FACE}`;
  const tight = texts.reduce((s, t) => s + g.measureText(t).width, px) > b.w;
  word(g, texts[0], b.x, y - px * (tight ? 1.95 : 0.85), px, LOW, "left", 600);
  word(g, texts[1], b.x + b.w, y - px * 0.85, px, HIGH, "right", 600);
};

const board = (pen) => {
  const { g, o, b, px, small } = pen;
  const u = Math.min(b.w / 6, b.h / 5);
  const [x0, y0] = [b.x + (b.w - 6 * u) / 2, b.y + (b.h - 5 * u) / 2];
  const mid = (s) => [x0 + ((s % 6) + 0.5) * u, y0 + (Math.floor(s / 6) + 0.5) * u];
  for (const s of SQUARES) {
    const [x, y] = mid(s);
    g.fillStyle = dark(s) ? "#8C6B4A" : "#E2C79C";
    g.fillRect(x - u / 2 + 1, y - u / 2 + 1, u - 2, u - 2);
  }
  for (const [s, t] of o.mate) {
    if (s > t) continue;
    const [[x1, y1], [x2, y2]] = [mid(s), mid(t)];
    g.beginPath();
    g.roundRect(x1 - u * 0.38, y1 - u * 0.38, x2 - x1 + u * 0.76, y2 - y1 + u * 0.76, u * 0.13);
    g.fillStyle = LOW;
    g.fill();
    const across = x1 === x2;
    line(g, across ? [[x1 - u * 0.26, (y1 + y2) / 2], [x1 + u * 0.26, (y1 + y2) / 2]] : [[(x1 + x2) / 2, y1 - u * 0.26], [(x1 + x2) / 2, y1 + u * 0.26]], "rgba(255,255,255,.55)", 2);
  }
  if (o.way) {
    const q = o.way.squares.map(mid);
    line(g, q, "#fff", small ? 7 : 9);
    line(g, q, INK, small ? 3 : 4);
    for (const e of [q[0], q.at(-1)]) ball(g, ...e, u * 0.13, "#fff", INK, 3);
  }
  for (const s of o.marks ?? []) ball(g, ...mid(s), u * 0.2, HIGH, "#fff", 3);
  o.spots.push({ x: x0 + 3 * u, y: y0 + 2.5 * u, r: 4 * u, act: ([x, y]) => {
    const s = Math.floor((y - y0) / u) * 6 + Math.floor((x - x0) / u);
    if (x < x0 || x > x0 + 6 * u || !SQUARES.includes(s) || o.way) return;
    Object.assign(o, { marks: null, told: true, filling: false });
    if (o.mate.has(s)) {
      const t = o.mate.get(s);
      o.mate.delete(s);
      o.mate.delete(t);
      return;
    }
    const away = (t) => Math.hypot(x - mid(t)[0], y - mid(t)[1]);
    const t = beside(s).filter((q) => !o.mate.has(q)).sort((a, c) => away(a) - away(c))[0];
    if (t !== undefined) swap(o.mate, [s, t]);
  } });
  tip(pen, "Press a square near one of its edges", y0 - px * 0.5);
  meter(pen, o.mate.size / 2, o.marks ? o.marks.length : null, 0, 16, "dominoes", "marks");
};

// ── One net, four times ──────────────────────────────────────────────────────────────────────
const net = (pen, p) => {
  const { g, o, b, px, small, now } = pen;
  const pad = small ? 16 : 26;
  const flat = Object.fromEntries(KNOTS.map((k) => [k, [b.x + pad + ((b.w - 2 * pad) * PLACE[k][0]) / 6, b.y + pad + ((b.h - 2 * pad) * PLACE[k][1]) / 3.9]]));
  const unit = (b.h - 2 * pad) / 9;
  const hung = Object.fromEntries(KNOTS.map((k) => [k, [b.x + b.w * (0.14 + 0.18 * PLACE[k][1]), b.y + pad + unit * depths[k]]]));
  const shift = { C: -0.3, D: 0.35, F: -0.3, G: 0.3 };
  const slope = Object.fromEntries(KNOTS.map((k) => [k, [flat[k][0] + ((b.w - 2 * pad) * (shift[k] ?? 0)) / 6, b.y + pad + unit * (9 - o.heights[k])]]));
  const move = (a, c, t) => Object.fromEntries(KNOTS.map((k) => [k, [mix(a[k][0], c[k][0], t), mix(a[k][1], c[k][1], t)]]));
  const layout = [move(flat, hung, o.hang), flat, slope, flat];
  const q = clamp(p, 2, 5) - 2;
  const i = Math.min(2, Math.floor(q));
  const at = move(layout[i], layout[i + 1], ease(q - i));
  const whole = clamp(1.6 - 2.6 * Math.max(0, 2 - p, p - 5));
  const k = clamp(Math.round(p), 2, 5);
  const own = clamp(1.6 - 2.6 * Math.abs(p - k));
  const ends = THREADS.map(([a, c]) => [at[a], at[c]]);
  const on = (e, t) => [mix(ends[e][0][0], ends[e][1][0], t), mix(ends[e][0][1], ends[e][1][1], t)];

  g.globalAlpha = whole * (k === 2 || k === 4 ? 1 : 1 - 0.75 * own);
  THREADS.forEach(([a, c, l], e) => {
    const slack = k === 2 ? Math.max(0, l ** 2 - (depths[a] - depths[c]) ** 2) ** 0.5 * o.hang * own : 0;
    const [m, n] = on(e, 0.5);
    g.beginPath();
    g.moveTo(...ends[e][0]);
    g.quadraticCurveTo(m, n + slack * unit * 0.75, ...ends[e][1]);
    const taut = k === 2 && o.hang > 0.5 && Math.abs(depths[a] - depths[c]) === l;
    g.strokeStyle = taut ? LOW : INK;
    g.lineWidth = taut ? 3.5 : 2;
    g.stroke();
  });
  g.globalAlpha = whole * own;
  const label = (e, text, t = 0.5, dy = 0, colour = INK) => {
    const [x, y] = on(e, t);
    g.font = `600 ${px * 0.86}px ${FACE}`;
    const w = g.measureText(text).width + px * 0.5;
    g.fillStyle = pen.paper;
    g.beginPath();
    g.roundRect(x - w / 2, y + dy - px * 0.62, w, px * 1.2, px * 0.3);
    g.fill();
    word(g, text, x, y + dy + px * 0.28, px * 0.86, colour, "center", 600);
  };
  const knots = (paint, act) => {
    for (const n of KNOTS) {
      paint(n, ...at[n]);
      if (own > 0.6) act?.(n, ...at[n]);
    }
  };
  const R = small ? 12 : 16;
  const name = (n, x, y, fill, ink = "#fff") => {
    ball(g, x, y, R, fill, INK, 2);
    word(g, n, x, y + R * 0.36, R * 1.05, ink, "center", 600);
  };

  if (k === 2) {
    const joined = (a, c) => THREADS.findIndex((t) => (t[0] === a && t[1] === c) || (t[0] === c && t[1] === a));
    for (let j = 1; j < o.walk.length; j++) {
      const e = joined(o.walk[j - 1], o.walk[j]);
      line(g, ends[e], HIGH, small ? 5 : 7);
    }
    THREADS.forEach(([a, c, l], e) => label(e, String(l), 0.5, Math.max(0, l ** 2 - (depths[a] - depths[c]) ** 2) ** 0.5 * o.hang * unit * 0.375));
    knots((n, x, y) => name(n, x, y, o.walk.includes(n) ? HIGH : INK), (n, x, y) => o.spots.push({ x, y, r: 40, act: () => {
      const last = o.walk.at(-1);
      if (n === last && o.walk.length > 1) o.walk.pop();
      else if (last === "B" && n === "A") o.walk = ["A"];
      else if (last !== "B" && !o.walk.includes(n) && joined(last, n) >= 0) o.walk.push(n);
    } }));
    if (o.hang > 0.6) for (const n of KNOTS) if (n !== "A") word(g, `${depths[n]}`, at[n][0] + (at[n][0] > b.x + b.w * 0.6 ? R + px * 0.5 : -R - px * 0.5), at[n][1] + px * 0.3, px, LOW, "center", 600);
    const long = o.walk.slice(1).reduce((s, n, j) => s + THREADS[joined(o.walk[j], n)][2], 0);
    tip(pen, "Press a knot next to A, and go on", b.y - px * 0.1);
    meter(pen, o.lifted ? 9 : null, o.walk.at(-1) === "B" ? long : null, 0, 24, "height", "way");
    if (o.walk.at(-1) !== "B" && o.walk.length > 1) word(g, `so far ${long}`, b.x + b.w, b.y + b.h + px * 0.6, px * 0.9, HIGH, "right");
  }
  if (k === 3) {
    const f = small ? 3 : 4.6;
    THREADS.forEach(([a, c, w], e) => {
      line(g, ends[e], INK, w * f + 4);
      line(g, ends[e], "#E4F5F1", w * f);
      const v = o.flow[e];
      if (!v) return;
      line(g, ends[e], "#1E8C9E", Math.abs(v) * f);
      g.lineDashOffset = still ? 0 : (-Math.sign(v) * now) / 28;
      line(g, ends[e], "rgba(255,255,255,.75)", Math.max(2, Math.abs(v) * f * 0.25), [6, 16]);
      g.lineDashOffset = 0;
      if (o.sent && now - o.sent.when < 1100 && o.sent.way.includes(e)) line(g, ends[e], "rgba(255,255,255,.55)", Math.abs(v) * f + 2);
    });
    THREADS.forEach(([a, c, w], e) => {
      if (o.side.has(a) !== o.side.has(c)) {
        const [x, y] = less(ends[e][1], ends[e][0]);
        const l = Math.hypot(x, y);
        const [m, n] = on(e, 0.27);
        const h = (w * f) / 2 + 9;
        line(g, [[m - (y / l) * h, n + (x / l) * h], [m + (y / l) * h, n - (x / l) * h]], HIGH, small ? 5 : 7);
      }
      label(e, `${Math.abs(o.flow[e])} of ${w}`, 0.56);
    });
    knots((n, x, y) => name(n, x, y, o.side.has(n) ? HIGH : "#fff", o.side.has(n) ? "#fff" : INK), (n, x, y) => {
      if (n !== "A" && n !== "B") o.spots.push({ x, y, r: 40, act: () => (o.side.has(n) ? o.side.delete(n) : o.side.add(n)) });
    });
    tip(pen, "Press a knot to move the border", b.y - px * 0.1);
    meter(pen, out(o.flow, "A"), width(o.side), 0, 33, "water", "border");
  }
  if (k === 4) {
    const terms = THREADS.map(([a, c], e) => o.slope[e] * (o.heights[a] - o.heights[c]));
    THREADS.forEach((_, e) => {
      const v = o.slope[e];
      if (!v) return;
      const [from, to] = v > 0 ? ends[e] : [...ends[e]].reverse();
      const [x, y] = less(to, from);
      const l = Math.hypot(x, y) || 1;
      line(g, ends[e], "rgba(30,140,158,.45)", Math.abs(v) * (small ? 1.6 : 2.4) + 1);
      const m = [mix(from[0], to[0], 0.76), mix(from[1], to[1], 0.76)];
      const s = small ? 7 : 10;
      g.beginPath();
      g.moveTo(m[0] + (x / l) * s, m[1] + (y / l) * s);
      g.lineTo(m[0] - (y / l) * s * 0.7, m[1] + (x / l) * s * 0.7);
      g.lineTo(m[0] + (y / l) * s * 0.7, m[1] - (x / l) * s * 0.7);
      g.fillStyle = "#12606D";
      g.fill();
    });
    THREADS.forEach(([a, c], e) => {
      const v = o.slope[e];
      const d = Math.sign(v || 1) * (o.heights[a] - o.heights[c]);
      label(e, `${Math.abs(v)}·${d < 0 ? `(${show(d)})` : d}`, 0.45);
    });
    knots((n, x, y) => {
      name(n, x, y, n === "A" || n === "B" ? INK : "#fff", n === "A" || n === "B" ? "#fff" : INK);
      word(g, String(o.heights[n]), x, y - R - px * 0.35, px * 0.9, HIGH, "center", 600);
    }, (n, x, y) => {
      if (n !== "A" && n !== "B") o.spots.push({ x, y, r: 40, move: ([, v]) => (o.heights[n] = clamp(Math.round(9 - (v - b.y - pad) / unit), 0, 9)) });
    });
    tip(pen, "Pull a knot up or down", b.y - px * 0.1);
    const say = terms.filter((t) => t).map((t, j) => `${t < 0 ? "− " : j ? "+ " : ""}${Math.abs(t)}`).join(" ");
    word(g, say, b.x + b.w / 2, b.y + b.h + px * 1.3, small ? 13.5 : px);
    word(g, `= ${terms.reduce((s, t) => s + t, 0)} = 7 · 9`, b.x + b.w / 2, b.y + b.h + px * 2.8, px * 1.2, LOW, "center", 600);
  }
  if (k === 5) {
    THREADS.forEach(([, , w], e) => {
      const v = o.current[e];
      line(g, ends[e], INK, 2);
      line(g, ends[e], LOW, Math.min(1.6, Math.abs(v)) * (small ? 9 : 14));
      g.lineDashOffset = still ? 0 : (-Math.sign(v) * now * Math.min(1, Math.abs(v))) / 12;
      if (Math.abs(v) > 0.03) line(g, ends[e], "#fff", 2.5, [3, 15]);
      g.lineDashOffset = 0;
      label(e, String(w), 0.5);
    });
    LOOPS.forEach((loop, j) => {
      const ks = [...new Set(loop.flatMap(([e]) => THREADS[e].slice(0, 2)))];
      const [x, y] = [0, 1].map((c) => ks.reduce((s, n) => s + at[n][c], 0) / ks.length);
      const r = small ? 11 : 16;
      g.beginPath();
      g.arc(x, y, r, 0.5, 5.6);
      g.strokeStyle = LOW;
      g.lineWidth = small ? 3 : 4;
      g.stroke();
      const [u, v] = [x + r * Math.cos(5.6), y + r * Math.sin(5.6)];
      g.beginPath();
      g.moveTo(u + 6, v + 5);
      g.lineTo(u - 7, v + 1);
      g.lineTo(u + 5, v - 8);
      g.fillStyle = LOW;
      g.fill();
      if (own > 0.6) o.spots.push({ x, y, r: 34, act: () => Object.assign(o, { settling: 0 }) && settleLoop(o.current, j) });
    });
    knots((n, x, y) => {
      const r = R * 1.35;
      ball(g, x, y, r, "#fff");
      g.save();
      g.beginPath();
      g.arc(x, y, r, 0, TAU);
      g.clip();
      g.fillStyle = "#8FB0FF";
      g.fillRect(x - r, y + r - 2 * r * o.volts[n], 2 * r, 2 * r);
      g.restore();
      ball(g, x, y, r, null, HIGH, 3);
      word(g, n === "A" || n === "B" ? n : o.volts[n].toFixed(2).replace(/^0/, ""), x, y + r * 0.3, r * 0.86, INK, "center", 600);
    }, (n, x, y) => {
      if (n !== "A" && n !== "B") o.spots.push({ x, y, r: 36, act: () => Object.assign(o, { settling: 0 }) && settleKnot(o.volts, n) });
    });
    tip(pen, "Press a knot, press a loop", b.y - px * 0.1);
    meter(pen, 1 / loss(o.current), power(o.volts), 0, 4, "1/Q", "P");
  }
  g.globalAlpha = 1;
};

const wall = (pen) => {
  const { g, o, b, px, small } = pen;
  const u = Math.min(b.w / 10, b.h / 7.6);
  const [x0, y0] = [b.x + (b.w - 10 * u) / 2, b.y + (b.h - 7.6 * u) / 2];
  const X = ([x, y]) => [x0 + x * u, y0 + y * u];
  const back = ([x, y]) => [(x - x0) / u, (y - y0) / u];
  g.beginPath();
  GARDEN.forEach((q, i) => (i ? g.lineTo(...X(q)) : g.moveTo(...X(q))));
  g.closePath();
  g.fillStyle = "#3F8A3C";
  g.fill();
  g.save();
  g.clip();
  for (let i = 0; i < 70; i++) {
    const [x, y] = [4 + 6 * ((i * 0.7549) % 1), 0.6 + 6.4 * ((i * 0.5698) % 1)];
    ball(g, ...X([x, y]), u * (0.07 + 0.05 * (i % 3)), ["#F7E08A", "#F4A9B8", "#7DBB5E", "#fff"][i % 4]);
  }
  g.restore();
  // The wall touches the garden on the side of p. `turn` is the direction from p to the wall, and n the opposite one.
  const n = [-Math.cos(o.turn), -Math.sin(o.turn)];
  const c = Math.max(...GARDEN.map((q) => dot2(q, n)));
  const far = dot2(o.stand, n) - c;
  const foot = [o.stand[0] - far * n[0], o.stand[1] - far * n[1]];
  const along = [-n[1], n[0]];
  g.save();
  g.beginPath();
  g.rect(b.x, b.y + px * 0.3, b.w, b.h - px * 0.3);
  g.clip();
  line(g, [-14, 14].map((t) => X([foot[0] + t * along[0], foot[1] + t * along[1]])), far > 0 ? LOW : "rgba(194,20,47,.35)", small ? 6 : 9);
  g.restore();
  if (far > 0) line(g, [X(o.stand), X(foot)], LOW, 3, [5, 5]);
  line(g, [X(o.stand), X(o.end)], HIGH, small ? 4 : 5);
  const hold = [o.stand[0] - 1.5 * n[0], o.stand[1] - 1.5 * n[1]];
  ball(g, ...X(hold), small ? 9 : 12, LOW, "#fff", 3);
  ball(g, ...X(o.end), small ? 10 : 13, HIGH, "#fff", 3);
  ball(g, ...X(o.stand), small ? 10 : 13, INK, "#fff", 3);
  const [sx, sy] = X(o.stand);
  word(g, "p", sx - px * 1.1, sy + px * 0.3, px * 1.15, INK, "center", 600);
  const spot = (q, move) => o.spots.push({ x: X(q)[0], y: X(q)[1], r: 36, move: (e) => move(back(e)) });
  spot(o.end, (q) => (o.end = nearest(q, GARDEN)));
  spot(hold, (q) => (o.turn = Math.atan2(q[1] - o.stand[1], q[0] - o.stand[0])));
  spot(o.stand, (q) => {
    const s = [clamp(q[0], 0.4, 9.6), clamp(q[1], 0.4, 7.2)];
    const k = nearest(s, GARDEN);
    if (Math.hypot(...less(k, s)) > 0.8) o.stand = s;
  });
  tip(pen, "Drag the blue end and the red post", b.y - px * 0.1);
  meter(pen, Math.max(0, far), Math.hypot(...less(o.end, o.stand)), 0, 9, far > 0 ? "wall" : "the wall is not between", "rope");
};

const players = (pen) => {
  const { g, o, b, px, small } = pen;
  const T = TABLES[o.table];
  const row = px * 1.35;
  // On a phone held sideways the table stands beside the plot.
  const beside = b.h < 200 && b.w > 420;
  const span = beside ? b.w * 0.56 : b.w;
  const cell = Math.min(span / 7, px * 3);
  const left = b.x + (span - cell * 6) / 2;
  const first = b.y + (beside ? b.h * 0.35 : 0);
  ["first row", "second row"].forEach((name, r) => {
    word(g, name, left + cell * 1.8, first + row * (r + 0.4), px * 0.9, INK, "right");
    T.forEach((c, j) => word(g, show(c[r]), left + cell * (2.6 + j), first + row * (r + 0.4), px, INK, "center", 600));
  });
  const top = beside ? b.y : b.y + row * 1.9;
  const u = Math.min(b.w, b.y + b.h - top) / 8;
  const [x0, y0] = [b.x + b.w * (beside ? 0.79 : 0.5) - u, top + 5 * u];
  const X = ([x, y]) => [x0 + x * u, y0 - y * u];
  const back = ([x, y]) => [(x - x0) / u, (y0 - y) / u];
  const m = Math.max(...o.mine);
  const box = [x0 - 3 * u, y0 - 5 * u, 8 * u, 8 * u];
  g.save();
  g.beginPath();
  g.rect(...box);
  g.clip();
  g.fillStyle = "rgba(255,255,255,.4)";
  g.fillRect(...box);
  // The corner in which both coordinates are at most m.
  const [cx, cy] = X([m, m]);
  g.fillStyle = "rgba(23,70,201,.16)";
  g.fillRect(box[0], cy, cx - box[0], box[1] + box[3] - cy);
  line(g, [[box[0], cy], [cx, cy], [cx, box[1] + box[3]]], HIGH, 2, [4, 4]);
  line(g, [X([-3, 0]), X([5, 0])], "rgba(23,23,31,.4)", 1.5);
  line(g, [X([0, -3]), X([0, 5])], "rgba(23,23,31,.4)", 1.5);
  line(g, [X([-3, -3]), X([5, 5])], "rgba(23,23,31,.4)", 1.5, [2, 6]);
  const H = hull(T);
  g.beginPath();
  H.forEach((q, i) => (i ? g.lineTo(...X(q)) : g.moveTo(...X(q))));
  g.closePath();
  g.fillStyle = "rgba(242,178,51,.75)";
  g.fill();
  g.strokeStyle = INK;
  g.lineWidth = 2;
  g.stroke();
  const v = sure(T, o.share);
  const s = [o.share, 1 - o.share];
  const l = Math.hypot(...s);
  const dir = [-s[1] / l, s[0] / l];
  line(g, [-14, 14].map((t) => X([v + t * dir[0], v + t * dir[1]])), LOW, small ? 4 : 5);
  g.restore();
  T.forEach((c) => ball(g, ...X(c), small ? 5 : 7, INK));
  ball(g, ...X([v, v]), small ? 5 : 7, LOW, "#fff", 2);
  // The grip stays inside the plot.
  const room = Math.min(2.3, dir[0] ? (v + 2.8) / -dir[0] : 9, dir[1] ? (4.8 - v) / dir[1] : 9);
  const hold = [v + room * dir[0], v + room * dir[1]];
  ball(g, ...X(hold), small ? 9 : 12, LOW, "#fff", 3);
  ball(g, ...X(o.mine), small ? 10 : 13, HIGH, "#fff", 3);
  o.spots.push({ x: X(o.mine)[0], y: X(o.mine)[1], r: 36, move: (e) => {
    const q = nearest(back(e), H);
    const z = holding(H);
    o.mine = Math.hypot(...less(q, z)) < 0.12 ? z : q;
  } });
  o.spots.push({ x: X(hold)[0], y: X(hold)[1], r: 36, move: (e) => {
    const [x, y] = less(back(e), [v, v]);
    const [q, r] = [Math.max(0, y), Math.max(0, -x)];
    if (q + r <= 0.2) return;
    // Whole parts in a hundred, or your best mixture if it is that near.
    const [share, z] = [q / (q + r), fairest(T)];
    o.share = Math.abs(share - z) < 0.012 ? z : Math.round(share * 100) / 100;
  } });
  const right = box[0] + box[2];
  const part = Math.round(o.share * 1000) / 10;
  if (!small) word(g, `rows ${Math.abs(part - o.share * 100) < 1e-9 ? "" : "≈ "}${String(part)} : ${String(Math.round((100 - part) * 10) / 10)}`, right - 6, box[1] + box[3] - 8, px * 0.9, LOW, "right", 600);
  meter(pen, v, m, -3, 5, "you get at least", "at most");
};

const corner = (pen) => {
  const { g, o, b, px } = pen;
  const c = [b.x + b.w / 2, b.y + b.h * 0.5];
  const r = Math.min(b.w * 0.46, b.h * 0.47);
  const at = (a, k = 1) => [c[0] + k * r * Math.cos(a), c[1] + k * r * Math.sin(a)];
  const A = [-Math.PI / 2, Math.PI / 6, (5 * Math.PI) / 6];
  const face = (i) => A[i] + Math.PI / 3;
  const TINT = ["#F6EFD9", "#C9B7E3", "#A993CF"];
  A.forEach((a, i) => {
    g.beginPath();
    g.moveTo(...c);
    g.lineTo(...at(a));
    g.lineTo(...at(face(i)));
    g.lineTo(...at(A[(i + 1) % 3]));
    g.closePath();
    g.fillStyle = TINT[i];
    g.fill();
    g.strokeStyle = INK;
    g.lineWidth = 2.5;
    g.stroke();
  });
  const mid = (i) => at(face(i), 0.5);
  A.forEach((a, i) => {
    if (!o.halves && i) return;
    const j = (i + 2) % 3;
    g.lineCap = "round";
    g.lineJoin = "round";
    line(g, [mid(j), at(a, 0.5), mid(i)], LOW, r * (o.halves ? 0.11 : 0.25));
    g.lineCap = "butt";
    g.lineJoin = "miter";
  });
  A.forEach((_, i) => {
    if (!o.halves && i === 1) return;
    const [x, y] = mid(i);
    const s = r * 0.1;
    ball(g, x, y, s, o.halves ? "#fff" : HIGH, "#fff", 3);
    if (!o.halves) return;
    g.beginPath();
    g.arc(x, y, s, Math.PI / 2, 1.5 * Math.PI);
    g.fillStyle = HIGH;
    g.fill();
    ball(g, x, y, s, null, HIGH, 2);
  });
  meter(pen, o.halves ? 1.5 : 1, o.halves ? 1.5 : 2, 0, 3, "dominoes", "marks");
};
