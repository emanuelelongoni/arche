// The arc "When only a sign is left": one sign stands under every picture, and it is the colour of the paper.
// White paper is plus, black paper is minus. When the sign changes, the other sheet is drawn over the picture.
import { clamp, ease, hint, mix, past, still, used } from "./engine.js";

const RED = "#D4232B";
const FACE = "Jost, sans-serif";
const TAU = 2 * Math.PI;
const PLUS = { paper: "#FFFFFF", ink: "#121212", soft: "#D9D9D6", mid: "#8B8B88", tile: "#F1F1EE" };
const MINUS = { paper: "#121212", ink: "#FFFFFF", soft: "#3A3A3A", mid: "#8F8F8F", tile: "#262626" };
const text = (v) => String(v).replace("-", "−");

// ── Orders and their signs ───────────────────────────────────────────────────────────────────
/** How many pairs of a list are the wrong way round. */
export const wrong = (l) => l.reduce((s, a, i) => s + l.slice(i + 1).filter((b) => b < a).length, 0);
export const signOf = (l) => (wrong(l) % 2 ? -1 : 1);

// ── The box ──────────────────────────────────────────────────────────────────────────────────
export const START = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 14, 16];
export const gapOf = (l) => l.indexOf(16);
/** The field in the lower right corner has a plus, its neighbours a minus. */
export const field = (i) => ((i % 4) + Math.floor(i / 4)) % 2 ? -1 : 1;
export const roads = (i) => [...(i % 4 ? [i - 1] : []), ...(i % 4 < 3 ? [i + 1] : []), ...(i > 3 ? [i - 4] : []), ...(i < 12 ? [i + 4] : [])];
const exchanged = (l, i, j) => l.map((v, k) => (k === i ? l[j] : k === j ? l[i] : v));
export const slid = (l, i) => (roads(gapOf(l)).includes(i) ? exchanged(l, i, gapOf(l)) : l);

// ── Seven places ─────────────────────────────────────────────────────────────────────────────
/** Six places in a ring, and one in the middle that is joined to two of them. */
export const NET = [[1, 5, 6], [0, 2], [1, 3], [2, 4, 6], [3, 5], [4, 0], [0, 3]];
/** The hours of the ring, beginning beside the top, and the middle. */
export const HOURS = ["", "0", "1", "2", "3", "4", "∞"];
/** The ways of the gap that send each tile from z to z + 1 and to 3 / (z − 2). */
export const ROUNDS = { large: [5, 4, 3, 2, 1, 0], small: [6, 3, 2, 1, 0] };
/** The shortest way of the gap from i to the top. */
export const home = (i) => {
  const ways = [[i]];
  for (const w of ways) {
    if (w.at(-1) === 0) return w.slice(1);
    NET[w.at(-1)].forEach((j) => w.includes(j) || ways.push([...w, j]));
  }
};
let table = null;
/** The class of each position of six tiles and the gap (0): two have the same if one can slide from one to the other. */
export const classes = () => {
  if (table) return table;
  table = new Map();
  const orders = (l) => (l.length < 2 ? [l] : l.flatMap((x, i) => orders([...l.slice(0, i), ...l.slice(i + 1)]).map((r) => [x, ...r])));
  let k = 0;
  for (const p of orders([1, 2, 3, 4, 5, 6])) {
    const first = [...p, 0];
    if (table.has(first.join(""))) continue;
    const todo = [first];
    table.set(first.join(""), k);
    while (todo.length) {
      const l = todo.pop();
      const h = l.indexOf(0);
      for (const j of NET[h]) {
        const m = exchanged(l, h, j);
        if (table.has(m.join(""))) continue;
        table.set(m.join(""), k);
        todo.push(m);
      }
    }
    k++;
  }
  return table;
};

// ── A triangle in three colours ──────────────────────────────────────────────────────────────
export const N = 7;
/** The points of the division, by their distances from the three sides. */
export const POINTS = [];
for (let i = 0; i <= N; i++) for (let j = 0; j <= N - i; j++) POINTS.push([N - i - j, j, i]);
const nameOf = new Map(POINTS.map((p, k) => [p.join(), k]));
/** The small triangles, each against the clock. */
export const SMALL = [];
POINTS.forEach(([a, b, c]) => {
  if (a > 0) SMALL.push([[a, b, c], [a - 1, b + 1, c], [a - 1, b, c + 1]].map((q) => nameOf.get(q.join())));
  if (a > 0 && b > 0) SMALL.push([[a - 1, b, c + 1], [a, b - 1, c + 1], [a, b, c]].map((q) => nameOf.get(q.join())));
});
/** The colours that a point may have: those of the corners between which it lies. */
export const allowed = (k) => [0, 1, 2].filter((i) => POINTS[k][i] > 0);
export const senseOf = (t, colours) => {
  const [a, b, c] = t.map((k) => colours[k]);
  if (a === b || b === c || a === c) return 0;
  return (b - a + 3) % 3 === 1 ? 1 : -1;
};

// ── A clock ──────────────────────────────────────────────────────────────────────────────────
export const PRIMES = [[11, 2], [13, 2], [5, 2], [7, 3]];
export const products = (p, a) => [...Array(p).keys()].map((x) => (a * x) % p);
export const rootOf = (p, a) => [...Array(p).keys()].find((x) => (x * x) % p === a);

// ── A band ───────────────────────────────────────────────────────────────────────────────────
/** A place of the band in space: how far round it is, and how far from the middle line. */
export const onBand = (u, s, twist) => {
  const a = TAU * u;
  const h = twist ? a / 2 : 1.2;
  const r = 1 + 0.42 * s * Math.cos(h);
  return [r * Math.sin(a), 0.42 * s * Math.sin(h), r * Math.cos(a)];
};

// ── Drawing ──────────────────────────────────────────────────────────────────────────────────
const word = (g, t, x, y, px, colour, weight = 400, align = "center", room = Infinity) => {
  g.font = `${weight} ${px}px ${FACE}`;
  const wide = g.measureText(t).width;
  if (wide > room) g.font = `${weight} ${(px * room) / wide}px ${FACE}`;
  g.textAlign = align;
  g.textBaseline = "alphabetic";
  g.fillStyle = colour;
  g.fillText(t, x, y);
};
const trace = (g, l) => {
  g.beginPath();
  l.forEach((q, i) => (i ? g.lineTo(q[0], q[1]) : g.moveTo(q[0], q[1])));
};
const line = (g, l, colour, width, dash = []) => {
  trace(g, l);
  g.setLineDash(dash);
  g.strokeStyle = colour;
  g.lineWidth = width;
  g.lineJoin = g.lineCap = "round";
  g.stroke();
  g.setLineDash([]);
};
const area = (g, l, colour) => {
  trace(g, l);
  g.closePath();
  g.fillStyle = colour;
  g.fill();
};
const dot = (g, x, y, r, colour, rim = "", wide = 2) => {
  g.beginPath();
  g.arc(x, y, r, 0, TAU);
  g.fillStyle = colour;
  g.fill();
  if (!rim) return;
  g.strokeStyle = rim;
  g.lineWidth = wide;
  g.stroke();
};
const arrow = (g, a, b, colour, width) => {
  const l = Math.hypot(b[0] - a[0], b[1] - a[1]);
  if (l < 2) return;
  const [x, y] = [(b[0] - a[0]) / l, (b[1] - a[1]) / l];
  const k = Math.min(l, width * 4);
  line(g, [a, [b[0] - x * k * 0.7, b[1] - y * k * 0.7]], colour, width);
  area(g, [b, [b[0] - x * k - y * k * 0.5, b[1] - y * k + x * k * 0.5], [b[0] - x * k + y * k * 0.5, b[1] - y * k - x * k * 0.5]], colour);
};
/** A letter that has no symmetry, in a square from 0 to 1. */
const LETTER = [[0.28, 0.14], [0.44, 0.14], [0.44, 0.42], [0.68, 0.42], [0.68, 0.56], [0.44, 0.56], [0.44, 0.72], [0.78, 0.72], [0.78, 0.86], [0.28, 0.86]];

// ── The pictures. Each has a picture, a sign, and one or two lines that stand beside the sign ─────────────
const box = {
  size: (b) => {
    const s = Math.min(b.w, b.h);
    return { x: b.x + (b.w - s) / 2, y: b.y + (b.h - s) / 2, s, c: s / 4 };
  },
  sign: (o) => signOf(o.tiles) * field(gapOf(o.tiles)),
  lines: (o) => {
    if (o.p < 0.5) return [];
    const n = wrong(o.tiles);
    return [`${n} pair${n === 1 ? "" : "s"} the wrong way round: ${n % 2 ? "−" : "+"}`, `gap on a ${field(gapOf(o.tiles)) > 0 ? "dark" : "light"} field: ${field(gapOf(o.tiles)) > 0 ? "+" : "−"}`];
  },
  draw: ({ g, o, c, b }) => {
    const q = box.size(b);
    for (let i = 0; i < 16; i++) {
      g.fillStyle = field(i) > 0 ? "#77776F" : "#C9C9C2";
      g.fillRect(q.x + (i % 4) * q.c, q.y + Math.floor(i / 4) * q.c, q.c, q.c);
    }
    g.strokeStyle = c.ink;
    g.lineWidth = 3;
    g.strokeRect(q.x - 1.5, q.y - 1.5, q.s + 3, q.s + 3);
    for (let v = 1; v < 16; v++) {
      const [x, y] = o.place[v];
      const m = q.c * 0.06;
      const [X, Y] = [q.x + x * q.c + m, q.y + y * q.c + m];
      g.fillStyle = c.tile;
      g.fillRect(X, Y, q.c - 2 * m, q.c - 2 * m);
      g.strokeStyle = c.ink;
      g.lineWidth = 1.5;
      g.strokeRect(X, Y, q.c - 2 * m, q.c - 2 * m);
      const i = o.tiles.indexOf(v);
      word(g, String(v), q.x + (x + 0.5) * q.c, q.y + (y + 0.5) * q.c + q.c * 0.15, q.c * 0.42, i === v - 1 ? c.ink : RED, 500);
    }
  },
  hint: "Press a tile beside the gap",
  press: (o, q, b) => {
    const s = box.size(b);
    const [x, y] = [Math.floor((q[0] - s.x) / s.c), Math.floor((q[1] - s.y) / s.c)];
    if (x < 0 || x > 3 || y < 0 || y > 3) return false;
    const next = slid(o.tiles, x + 4 * y);
    if (next === o.tiles) return false;
    o.queue = 0;
    o.tiles = next;
    return true;
  },
};

/** Threads from one row to the next. `xs` gives for each thread the beginning and the end; returned are the crossings. */
const strands = (g, c, from, to, x, y0, y1, bend, seed, wide) => {
  const n = from.length;
  const M = 72;
  const gap = x(1) - x(0);
  const ways = from.map((a, i) => [...Array(M + 1).keys()].map((k) => {
    const t = k / M;
    const e = Math.sin(Math.PI * t) ** 2;
    // Even a straight thread leans a little to one side, so that never three go through one point.
    return mix(x(a), x(to[i]), ease(t)) + gap * e * 0.24 * Math.sin(i * i * 1.3 + i) + bend * gap * e * (1.1 * Math.sin(TAU * (1.5 * t) + i * 2.4 + seed) + 0.6 * Math.sin(TAU * 2.5 * t + i * 1.3 + seed));
  }));
  const y = (k) => mix(y0, y1, k / M);
  ways.forEach((w) => line(g, w.map((v, k) => [v, y(k)]), c.ink, wide));
  let count = 0;
  for (let i = 0; i < n; i++)
    for (let j = i + 1; j < n; j++)
      for (let k = 0; k < M; k++) {
        const [a, b] = [ways[i][k] - ways[j][k], ways[i][k + 1] - ways[j][k + 1]];
        if (a > 0 === b > 0) continue;
        count++;
        const t = a / (a - b);
        dot(g, mix(ways[i][k], ways[i][k + 1], t), y(k + t), wide * 1.9, RED, c.paper, 1.5);
      }
  return count;
};
const COUNT = 7;
const threads = {
  rows: (o, b) => {
    const px = Math.min(26, b.w / 16);
    const top = b.y + px * 1.3;
    const end = b.y + b.h - px * 1.4;
    return { px, top, end, mid: mix(top, end, o.two), x: (i) => b.x + (b.w * (i + 0.5)) / COUNT };
  },
  sign: (o) => signOf(o.first) * (o.twice ? signOf(o.second) : 1),
  lines: (o) => {
    const [n, m] = o.crossings;
    if (!o.twice) return [n === 1 ? "1 crossing" : `${n} crossings`];
    return [`above ${n}: ${n % 2 ? "−" : "+"}`, `below ${m}: ${m % 2 ? "−" : "+"}`, `together ${n + m}`];
  },
  draw: ({ g, o, c, b, narrow }) => {
    const r = threads.rows(o, b);
    const wide = narrow ? 2.4 : 3.6;
    const all = [...Array(COUNT).keys()];
    // The first order takes the thread i to the place where i stands in the list.
    const mid = all.map((i) => o.ends[i]);
    const above = strands(g, c, all, mid, r.x, r.top + 8, r.mid - (o.two < 1 ? r.px : 0) - 4, o.bent, 0.3, wide);
    let below = 0;
    if (o.two < 1) below = strands(g, c, mid, all.map((i) => o.ends2[i]), r.x, r.mid + r.px * 0.35, r.end - 4, o.bent, 1.9, wide);
    if (o.settled) o.crossings = [above, below];
    all.forEach((i) => {
      word(g, String(i + 1), r.x(i), r.top - r.px * 0.25, r.px, c.ink, 500);
      word(g, String(i + 1), r.x(mid[i]), (o.two < 1 ? r.mid - r.px * 0.12 : r.end + r.px), r.px, c.ink, 500);
      if (o.two < 1) word(g, String(i + 1), r.x(o.ends2[i]), r.end + r.px, r.px, c.ink, 500);
    });
  },
  hint: "Pull at a lower end",
  press: (o, q, b) => {
    const r = threads.rows(o, b);
    if (q[1] < r.end - b.h * 0.25) return false;
    const i = clamp(Math.round(((q[0] - b.x) / b.w) * COUNT - 0.5), 0, COUNT - 1);
    // The thread that ends at this place now goes with the finger.
    o.pulled = i;
    o.held = "thread";
    return true;
  },
  move: (o, q, b) => {
    const i = clamp(Math.round(((q[0] - b.x) / b.w) * COUNT - 0.5), 0, COUNT - 1);
    while (o.pulled !== i) {
      const j = o.pulled + Math.sign(i - o.pulled);
      const l = o.twice ? "second" : "first";
      o[l] = exchanged(o[l], o.pulled, j);
      o.pulled = j;
    }
  },
};

/** The sign of a computed number: 0 only for an established zero, and null if it is smaller than what the machine may have got wrong. */
export const signed = (v, zero, wrong) => (zero ? 0 : Math.abs(v) > wrong ? Math.sign(v) : null);
/** Numbers so short that their products and sums are exact. */
const exact = (l) => l.every((x) => Number.isInteger(x * 1024) && Math.abs(x) < 1024);
const arrows = {
  frame: (b) => ({ u: Math.min(b.w, b.h) / 6.4, x: b.x + b.w * 0.36, y: b.y + b.h * 0.68 }),
  value: (o) => o.a[0] * o.b[1] - o.a[1] * o.b[0],
  // A thin parallelogram still has its sign. It is 0 if the arrows are the same, if one has no length, if both lie along one line of the grid, or if the calculation is exact.
  sign: (o) => {
    const [[p, q], [r, s]] = [o.a, o.b];
    const v = arrows.value(o);
    const zero = (p === r && q === s) || (!p && !q) || (!r && !s) || (!p && !r) || (!q && !s) || (exact([p, q, r, s]) && !v);
    return signed(v, zero, 1e-13 * (Math.abs(p * s) + Math.abs(q * r)));
  },
  lines: (o) => {
    const v = arrows.value(o);
    const s = arrows.sign(o);
    return [s === null ? "area too near 0 to tell the sign" : !s ? "area 0" : Math.abs(v) < 0.05 ? `area nearly 0, but ${v > 0 ? "positive" : "negative"}` : `area about ${text(v.toFixed(1))}`];
  },
  draw: ({ g, o, c, b, narrow }) => {
    const f = arrows.frame(b);
    const at = ([x, y]) => [f.x + x * f.u, f.y - y * f.u];
    for (let i = -20; i <= 20; i++) {
      const [X, Y] = at([i, i]);
      if (X > b.x && X < b.x + b.w) line(g, [[X, b.y], [X, b.y + b.h]], c.soft, 1);
      if (Y > b.y && Y < b.y + b.h) line(g, [[b.x, Y], [b.x + b.w, Y]], c.soft, 1);
    }
    const to = ([s, t]) => at([s * o.a[0] + t * o.b[0], s * o.a[1] + t * o.b[1]]);
    g.globalAlpha *= 0.55;
    area(g, [[0, 0], [1, 0], [1, 1], [0, 1]].map(to), c.mid);
    g.globalAlpha /= 0.55;
    area(g, LETTER.map(to), c.ink);
    const wide = narrow ? 3 : 5;
    arrow(g, at([0, 0]), at(o.a), RED, wide);
    arrow(g, at([0, 0]), at(o.b), c.ink, wide);
    const px = narrow ? 18 : 25;
    [["a", o.a, RED], ["b", o.b, c.ink]].forEach(([t, v, k]) => {
      const l = Math.hypot(...v) || 1;
      const [x, y] = at(v);
      dot(g, x, y, narrow ? 6 : 8, k, c.paper, 2);
      word(g, t, x + (v[0] / l) * px, y - (v[1] / l) * px + px * 0.3, px, k, 500);
    });
  },
  hint: "Pull at a tip",
  press: (o, q, b) => {
    const f = arrows.frame(b);
    const d = (v) => Math.hypot(f.x + v[0] * f.u - q[0], f.y - v[1] * f.u - q[1]);
    const k = d(o.a) < d(o.b) ? "a" : "b";
    if (d(o[k]) > 46) return false;
    o.held = "tip";
    o.tip = k;
    o.play = null;
    return true;
  },
  move: (o, q, b) => {
    const f = arrows.frame(b);
    const x = clamp(q[0], b.x + 8, b.x + b.w - 8);
    const y = clamp(q[1], b.y + 8, b.y + b.h - 8);
    o[o.tip] = [(x - f.x) / f.u, (f.y - y) / f.u];
  },
};

const LEAN = 0.62;
const band = {
  turned: (o) => (o.twist ? ((Math.floor(o.far - o.seam) % 2) + 2) % 2 : 0),
  sign: (o) => (o.halved ? 0 : band.turned(o) ? -1 : 1),
  lines: (o) => (o.halved ? [o.twist ? "cut along the middle: 1 piece" : "cut along the middle: 2 pieces"] : [band.turned(o) ? "in mirror writing" : "as on the strip"]),
  draw: ({ g, o, c, b, narrow }) => {
    const tall = b.h * 0.24;
    const up = { ...b, h: b.h - tall - (narrow ? 14 : 30) };
    const unit = Math.min(up.w / 2.95, up.h / 1.95);
    const [cx, cy] = [b.x + b.w / 2, up.y + up.h * 0.5];
    const [cl, sl] = [Math.cos(LEAN), Math.sin(LEAN)];
    const look = 0.12;
    const view = (u, s) => {
      const [x, y, z] = onBand(u + look, s, o.twist);
      return [cx + x * unit, cy - (y * cl - z * sl) * unit, y * sl + z * cl];
    };
    const halves = o.halved ? [[-1, -0.12], [0.12, 1]] : [[-1, 0], [0, 1]];
    const bits = [];
    const M = 110;
    halves.forEach(([lo, hi], k) => {
      for (let i = 0; i < M; i++) {
        const quad = [view(i / M, lo), view((i + 1.15) / M, lo), view((i + 1.15) / M, hi), view(i / M, hi)];
        const e = [quad[1][0] - quad[0][0], quad[1][1] - quad[0][1], quad[3][0] - quad[0][0], quad[3][1] - quad[0][1]];
        const l = Math.abs(e[0] * e[3] - e[1] * e[2]) / (Math.hypot(e[0], e[1]) * Math.hypot(e[2], e[3]) || 1);
        const v = Math.round(mix(118, 214, l));
        bits.push([quad.reduce((s, q) => s + q[2], 0) / 4, () => {
          area(g, quad, o.halved && !o.twist && k ? `rgb(${v},${Math.round(v * 0.45)},${Math.round(v * 0.42)})` : `rgb(${v},${v},${v - 5})`);
          const edge = [[quad[0], quad[1]], [quad[3], quad[2]]];
          edge.forEach((q, j) => (o.halved || j === k) && line(g, q, c.ink, narrow ? 1.5 : 2.2));
        }]);
      }
    });
    // The seam.
    const seam = [...Array(9).keys()].map((i) => view(o.seam, i / 4 - 1));
    bits.push([seam[4][2] + 0.03, () => line(g, seam, RED, narrow ? 2 : 3)]);
    if (!o.halved) {
      // The letter is a piece of the paper, and is carried along with it.
      const place = LETTER.map(([x, y]) => view(o.far + (x - 0.5) * 0.17, (y - 0.5) * 1.5));
      bits.push([place.reduce((s, q) => s + q[2], 0) / place.length + 0.12, () => area(g, place, RED)]);
    }
    bits.sort((p, q) => p[0] - q[0]).forEach(([, f]) => f());
    // The strip, cut open at the seam.
    const f = { x: b.x + 4, y: b.y + b.h - tall, w: b.w - 8, h: tall };
    const col = "#C9C9C2";
    if (o.halved) {
      g.fillStyle = col;
      g.fillRect(f.x, f.y, f.w, f.h * 0.44);
      g.fillStyle = o.twist ? col : "#D98A83";
      g.fillRect(f.x, f.y + f.h * 0.56, f.w, f.h * 0.44);
    } else {
      g.fillStyle = col;
      g.fillRect(f.x, f.y, f.w, f.h);
      const u = o.far - o.seam - Math.floor(o.far - o.seam);
      const side = band.turned(o) ? -1 : 1;
      g.save();
      g.beginPath();
      g.rect(f.x, f.y, f.w, f.h);
      g.clip();
      for (const k of [-1, 0, 1]) {
        // What is over one end of the strip comes in at the other one, turned over if there is a twist.
        const s = side * (o.twist && k ? -1 : 1);
        area(g, LETTER.map(([x, y]) => [f.x + (u + k + (x - 0.5) * 0.17) * f.w, f.y + f.h / 2 - s * (y - 0.5) * 0.75 * f.h]), RED);
      }
      g.restore();
    }
    // The arrows say how the ends are glued.
    const y = [f.y + f.h - 4, f.y + 4];
    arrow(g, [f.x, y[0]], [f.x, y[1]], RED, 3);
    arrow(g, [f.x + f.w, y[o.twist ? 1 : 0]], [f.x + f.w, y[o.twist ? 0 : 1]], RED, 3);
  },
};

const triangle = {
  place: (b, k) => {
    const s = Math.min(b.w * 0.96, (b.h * 0.94) / 0.866);
    const [x0, y0] = [b.x + (b.w - s) / 2, b.y + (b.h + s * 0.866) / 2];
    const [, q, r] = POINTS[k];
    return [x0 + ((q + r / 2) / N) * s, y0 - (r / N) * 0.866 * s];
  },
  sums: (o) => SMALL.map((t) => senseOf(t, o.colours)).reduce((s, v) => [s[0] + (v > 0), s[1] + (v < 0)], [0, 0]),
  sign: () => 1,
  lines: (o) => {
    const [m, n] = triangle.sums(o);
    return [`${m} plus, ${n} minus`, `${m} − ${n} = ${text(m - n)}`];
  },
  draw: ({ g, o, c, b, narrow }) => {
    const at = POINTS.map((_, k) => triangle.place(b, k));
    const r = Math.min(b.w, b.h) / N / 5.4;
    SMALL.forEach((t) => {
      const v = senseOf(t, o.colours);
      const q = t.map((k) => at[k]);
      if (v) area(g, q, v > 0 ? "#F3B4AE" : "#B9B9B4");
      line(g, [...q, q[0]], c.mid, 1);
    });
    SMALL.forEach((t) => {
      const v = senseOf(t, o.colours);
      if (!v) return;
      const [x, y] = [0, 1].map((i) => t.reduce((s, k) => s + at[k][i], 0) / 3);
      const l = r * 0.75;
      line(g, [[x - l, y], [x + l, y]], c.ink, narrow ? 2 : 3.2);
      if (v > 0) line(g, [[x, y - l], [x, y + l]], c.ink, narrow ? 2 : 3.2);
    });
    // The steps between red and black.
    if (o.p > 5.5 || past(o, "edges") > -60)
      SMALL.forEach((t) => t.forEach((k, i) => {
        const m = t[(i + 1) % 3];
        if (o.colours[k] === 0 && o.colours[m] === 1) line(g, [at[k], at[m]], c.ink, narrow ? 3 : 5);
      }));
    at.forEach(([x, y], k) => dot(g, x, y, r * (allowed(k).length === 1 ? 1.35 : 1), [RED, c.ink, c.paper][o.colours[k]], c.ink, narrow ? 1.5 : 2.2));
  },
  hint: "Press a point",
  press: (o, q, b) => {
    const [d, k] = POINTS.map((_, i) => [Math.hypot(...triangle.place(b, i).map((v, j) => v - q[j])), i]).sort((x, y) => x[0] - y[0])[0];
    const l = allowed(k);
    if (d > 30 || l.length < 2) return false;
    o.colours[k] = l[(l.indexOf(o.colours[k]) + 1) % l.length];
    return true;
  },
};

const clock = {
  now: (o) => PRIMES[o.prime][0],
  sign: (o) => signOf(products(clock.now(o), o.times)),
  lines: (o) => {
    const p = clock.now(o);
    const r = rootOf(p, o.times);
    const n = wrong(products(p, o.times));
    return [`times ${o.times}, ${p} hours: ${n} crossings`, r === undefined ? `${o.times} is not a square` : `${o.times} is a square: ${r} · ${r} = ${r * r}`];
  },
  draw: ({ g, o, c, b, narrow }) => {
    const [p, r] = PRIMES[o.prime];
    const l = products(p, o.times);
    if (o.p > 6.5 || past(o, "power") > -40) {
      // The hours in the order of the powers of g. Multiplying turns the whole wheel.
      const R = Math.min(b.w, b.h) * 0.4;
      const [cx, cy] = [b.x + b.w / 2, b.y + b.h / 2];
      const ring = [...Array(p - 1).keys()].map((k) => r ** k % p);
      const k = ring.indexOf(o.times);
      const at = (i, s = 1) => [cx + R * s * Math.sin((TAU * i) / (p - 1)), cy - R * s * Math.cos((TAU * i) / (p - 1))];
      line(g, [...Array(97).keys()].map((i) => at((i * (p - 1)) / 96)), c.soft, 2);
      ring.forEach((_, i) => k && arrow(g, at(i, 0.86), at(i + k, 0.86), i % 2 ? c.mid : c.ink, narrow ? 1.6 : 2.4));
      ring.forEach((v, i) => {
        const [x, y] = at(i);
        const px = narrow ? 13 : 19;
        dot(g, x, y, px, c.paper, i % 2 ? c.mid : RED, 2.5);
        word(g, String(v), x, y + px * 0.36, px, c.ink, 500);
      });
      word(g, `g = ${r}`, cx, cy + 5, narrow ? 15 : 20, c.ink, 500);
      return;
    }
    const px = Math.min(24, b.w / (p * 1.5));
    const x = (i) => b.x + (b.w * (i + 0.5)) / p;
    strands(g, c, [...Array(p).keys()], l, x, b.y + px * 1.4, b.y + b.h - px * 1.3, 0, 0, narrow ? 2 : 3);
    for (let i = 0; i < p; i++) {
      word(g, String(i), x(i), b.y + px, px, c.ink, 500);
      word(g, String(i), x(i), b.y + b.h - px * 0.2, px, c.ink, 500);
    }
  },
};

const STATES = [[1, 2], [2, 3], [1, 4], [3, 5]];
const wave = (k, x) => Math.sin(Math.PI * k * x);
/** For the states u and (1 - t)v + tu. The part tu falls out, and what remains is a factor. */
export const pairState = ([u, v], t, x, y) => (1 - t) * (wave(u, x) * wave(v, y) - wave(v, x) * wave(u, y));
/** Its sign: 0 on the diagonal, on the walls and for t = 1, and null where the sines are not known well enough. */
export const pairSign = ([u, v], t, x, y) => {
  const wall = [x, y].some((s) => s === 0 || s === 1);
  const size = [u, v].reduce((s, k) => s + Math.abs(wave(k, x)) + Math.abs(wave(k, y)), 0);
  return signed(pairState([u, v], 0, x, y), t === 1 || x === y || wall, 2e-14 * size);
};
const S = 120;
const electrons = {
  frame: (b) => {
    const s = Math.min(b.w, b.h - 4);
    return { x: b.x + (b.w - s) / 2, y: b.y + (b.h - s) / 2, s };
  },
  value: (o) => pairState(STATES[o.state], o.like, ...o.pair),
  sign: (o) => pairSign(STATES[o.state], o.like, ...o.pair),
  lines: (o) => {
    if (o.like === 1) return ["the same state twice:", "f = 0 everywhere"];
    const v = electrons.value(o);
    const s = electrons.sign(o);
    if (s === null) return ["f(x, y) too near 0", "to tell the sign"];
    if (!s) return ["f(x, y) = 0"];
    return Math.abs(v) < 0.05 ? [`f(x, y) nearly 0, but ${v > 0 ? "positive" : "negative"}`] : [`f(x, y) ≈ ${text(v.toFixed(1))}`, `f(y, x) ≈ ${text((-v).toFixed(1))}`];
  },
  draw: ({ g, o, c, b, narrow }) => {
    const f = electrons.frame(b);
    const key = `${o.state},${o.like.toFixed(3)}`;
    if (o.sheetKey !== key) {
      o.sheetKey = key;
      o.sheet ??= Object.assign(document.createElement("canvas"), { width: S, height: S });
      const h = o.sheet.getContext("2d");
      const img = h.createImageData(S, S);
      const val = [];
      for (let j = 0; j < S; j++) for (let i = 0; i < S; i++) val.push(pairState(STATES[o.state], o.like, (i + 0.5) / S, 1 - (j + 0.5) / S));
      const top = 1.9;
      val.forEach((v, q) => {
        const k = clamp(128 + (127 * v) / top * 1.15, 0, 255);
        img.data.set([k, k, k, 255], 4 * q);
      });
      h.putImageData(img, 0, 0);
    }
    g.imageSmoothingEnabled = true;
    g.drawImage(o.sheet, f.x, f.y, f.s, f.s);
    g.strokeStyle = c.ink;
    g.lineWidth = 2;
    g.strokeRect(f.x, f.y, f.s, f.s);
    line(g, [[f.x, f.y + f.s], [f.x + f.s, f.y]], RED, narrow ? 2.5 : 4);
    const at = ([x, y]) => [f.x + x * f.s, f.y + (1 - y) * f.s];
    const [p, q] = [at(o.pair), at([o.pair[1], o.pair[0]])];
    line(g, [p, q], RED, 1.5, [5, 5]);
    dot(g, ...q, narrow ? 6 : 8, "#808080", RED, 2.5);
    dot(g, ...p, narrow ? 9 : 12, RED, "#FFFFFF", 2.5);
    const px = narrow ? 14 : 18;
    word(g, "x", f.x + f.s - px * 0.6, f.y + f.s - px * 0.5, px, RED, 500);
    word(g, "y", f.x + px * 0.7, f.y + px, px, RED, 500);
  },
  hint: "Pull the point",
  press: (o, q, b) => {
    const f = electrons.frame(b);
    if (q[0] < f.x || q[0] > f.x + f.s || q[1] < f.y || q[1] > f.y + f.s) return false;
    o.held = "pair";
    electrons.move(o, q, b);
    return true;
  },
  move: (o, q, b) => {
    const f = electrons.frame(b);
    o.pair = [clamp((q[0] - f.x) / f.s), clamp(1 - (q[1] - f.y) / f.s)];
  },
};

const places = {
  at: (b, i) => {
    const R = Math.min(b.w * 0.44, b.h * 0.44);
    const [x, y] = [b.x + b.w / 2, b.y + b.h / 2];
    return i === 6 ? [x, y] : [x + R * Math.sin((TAU * i) / 6), y - R * Math.cos((TAU * i) / 6)];
  },
  sign: () => 1,
  classOf: (o) => classes().get(o.seven.join("")),
  lines: () => [],
  draw: ({ g, o, c, b }) => {
    const r = Math.min(b.w, b.h) * 0.092;
    NET.forEach((l, i) => l.forEach((j) => j > i && line(g, [places.at(b, i), places.at(b, j)], c.ink, 4)));
    NET.forEach((_, i) => dot(g, ...places.at(b, i), r * 0.8, c.soft, c.ink, 2));
    for (let v = 1; v < 7; v++) {
      const [x, y] = o.spot[v].map((t, k) => t * [b.w, b.h][k] + [b.x, b.y][k]);
      dot(g, x, y, r, c.tile, c.ink, 2.5);
      word(g, String(v), x, y + r * 0.38, r * 1.1, c.ink, 500);
    }
    if (!o.numbered && past(o, "line") < -80) return;
    const [X, Y] = places.at(b, 6);
    NET.forEach((_, i) => {
      if (!i) return;
      // Inside the ring, beside the lines.
      const [x, y] = places.at(b, i);
      const [dx, dy] = [X - x, Y - y];
      const l = Math.hypot(dx, dy) || 1;
      const [px, py] = i === 6 ? [X + r * 1.75, Y] : i === 3 ? [x + r * 1.1, y - r * 1.5] : [x + (dx / l) * r * 1.8, y + (dy / l) * r * 1.8];
      word(g, HOURS[i], px, py + r * 0.42, r * 1.25, RED, 500);
    });
  },
  hint: "Press a tile beside the gap",
  press: (o, q, b) => {
    // The nearest place counts: on a low screen several of them are within reach.
    const far = NET.map((_, k) => Math.hypot(...places.at(b, k).map((v, j) => v - q[j])));
    const i = far.indexOf(Math.min(...far));
    const h = o.seven.indexOf(0);
    if (far[i] >= Math.max(30, b.w * 0.1) || !NET[h].includes(i)) return false;
    o.queue = 0;
    o.road = [];
    o.seven = exchanged(o.seven, i, h);
    return true;
  },
};

const PICTURES = [box, box, threads, arrows, band, triangle, clock, electrons, places];

export default {
  setup() {
    const o = this;
    Object.assign(o, {
      seat: 0, tone: null, target: 1, queue: 0, tiles: START, place: [...Array(17)].map((_, v) => [(START.indexOf(v) + 4) % 4, Math.floor(Math.max(0, START.indexOf(v)) / 4)]),
      first: [0, 1, 4, 3, 2, 5, 6], second: [2, 0, 1, 3, 4, 6, 5], ends: null, ends2: null, twice: false, two: 1, bent: 0, bending: 0, crossings: [3, 0],
      a: [2.4, 0.5], b: [0.7, 2], far: 0.25, farTo: 0.25, seam: 0, twist: true, halved: false,
      prime: 0, times: 3, state: 0, like: 0, likeTo: 0, pair: [0.68, 0.3], seven: [0, 1, 2, 3, 4, 5, 6], road: [], numbered: false, spot: null,
    });
    let seed = 5;
    o.chance = (n) => {
      seed = (seed * 48271) % 2147483647;
      return Math.floor((seed / 2147483647) * n);
    };
    o.paint = () => (o.colours = POINTS.map((_, k) => allowed(k)[o.chance(allowed(k).length)]));
    o.paint();
    const any = (n) => [...Array(n).keys()].reduce((l, _, i) => exchanged(l, i, i + o.chance(n - i)), [...Array(n).keys()]);
    const two = (n) => {
      const i = o.chance(n);
      return [i, (i + 1 + o.chance(n - 1)) % n];
    };
    const last = () => (o.twice ? "second" : "first");
    const tween = (a, b) => (o.play = { from: [o.a, o.b], to: [a, b], t: still ? 1 : 0 });
    // The gap first goes to the top, unless it is already on its way there. A round is taken as a whole or not at all.
    const round = (which) => {
      if (o.road.length > 18) return;
      const from = o.road.length ? o.road.at(-1) : o.seven.indexOf(0);
      Object.assign(o, { queue: 0, numbered: true, road: [...o.road, ...home(from), ...ROUNDS[which]] });
    };
    const act = {
      mix: () => (o.queue = 60),
      lift: () => {
        o.queue = 0;
        const l = o.tiles.map((v, i) => (v < 16 ? i : -1)).filter((i) => i >= 0);
        const [i, j] = two(15);
        o.tiles = exchanged(o.tiles, l[i], l[j]);
      },
      order: () => Object.assign(o, { queue: 0, tiles: START }),
      swap: () => (o[last()] = exchanged(o[last()], ...two(COUNT))),
      shuffle: () => (o[last()] = any(COUNT)),
      second: () => (o.twice = !o.twice),
      bend: () => (o.bending = o.bending ? 0 : 1),
      change: () => tween(o.b, o.a),
      over: () => (o.play = { from: [o.a, o.b], over: true, t: still ? 1 : 0 }),
      square: () => tween([1, 0], [0, 1]),
      round: () => Object.assign(o, { halved: false, farTo: Math.round(o.farTo - 0.25) + 1.25 }),
      seam: () => Object.assign(o, { halved: false, seam: (o.seam + 0.37) % 1 }),
      plain: () => Object.assign(o, { twist: !o.twist }),
      halve: () => (o.halved = !o.halved),
      colour: () => o.paint(),
      same: () => (o.colours = POINTS.map((_, k) => allowed(k)[0])),
      times: () => (o.times = o.times + 1 < clock.now(o) ? o.times + 1 : 2),
      prime: () => Object.assign(o, { prime: (o.prime + 1) % PRIMES.length, times: 2 }),
      states: () => Object.assign(o, { state: (o.state + 1) % STATES.length, like: 0, likeTo: 0 }),
      alike: () => (o.likeTo = o.likeTo ? 0 : 1),
      slide: () => Object.assign(o, { queue: 40, road: [] }),
      large: () => round("large"),
      small: () => round("small"),
      two: () => {
        Object.assign(o, { queue: 0, road: [] });
        const l = o.seven.map((v, i) => (v ? i : -1)).filter((i) => i >= 0);
        const [i, j] = two(6);
        o.seven = exchanged(o.seven, l[i], l[j]);
      },
      start: () => Object.assign(o, { queue: 0, road: [], seven: [0, 1, 2, 3, 4, 5, 6] }),
    };
    o.el.addEventListener("click", (e) => act[e.target.closest?.("[data-do]")?.dataset.do]?.());
    const point = (e) => {
      const b = o.cv.getBoundingClientRect();
      return [e.clientX - b.left, e.clientY - b.top];
    };
    o.cv.addEventListener("pointerdown", (e) => {
      const q = point(e);
      if (!o.area || !PICTURES[o.seat].press?.(o, q, o.area)) return;
      used[`sign${o.seat}`] = true;
      if (!o.held) return;
      o.cv.setPointerCapture(e.pointerId);
      e.preventDefault();
    });
    o.cv.addEventListener("pointermove", (e) => {
      const q = point(e);
      if (o.held) return PICTURES[o.seat].move(o, q, o.area);
      const b = o.area;
      const over = b && q[0] > b.x && q[0] < b.x + b.w && q[1] > b.y && q[1] < b.y + b.h;
      o.cv.style.cursor = over && PICTURES[o.seat].press ? "pointer" : "";
    });
    const end = () => (o.held = null);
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
    const seat = Math.min(PICTURES.length - 1, Math.round(p));
    if (seat !== o.seat) Object.assign(o, { seat, held: null, queue: 0, road: [] });
    const pic = PICTURES[seat];
    const m = o.narrow ? 14 : 30;
    const foot = o.narrow ? 58 : 104;
    const P = o.narrow ? { x: 12, y: o.r.y - 8, w: o.w - 24, h: o.r.h + 16 } : o.r;
    const head = pic.hint ? (o.narrow ? 6 : 4) : 0;
    const b = (o.area = { x: P.x + m, y: P.y + m + head, w: P.w - 2 * m, h: P.h - 2 * m - foot - head });
    step(o, dt, b);
    // The sheet follows the sign, but never so fast that it flickers.
    const s = pic.sign(o);
    if (s) o.target = s;
    const to = o.target < 0 ? 1 : 0;
    o.tone = o.tone === null || still ? to : o.tone + clamp(to - o.tone, -dt * 2.4, dt * 2.4);
    const t = ease(o.tone);

    g.setTransform(o.d, 0, 0, o.d, 0, 0);
    g.clearRect(0, 0, o.w, o.h);
    const alpha = clamp(1.35 - 2.7 * Math.abs(seat - Math.min(p, PICTURES.length - 1)));
    for (const [c, from, to2] of [[MINUS, 0, t], [PLUS, t, 1]]) {
      if (to2 - from < 0.001) continue;
      g.save();
      g.beginPath();
      g.rect(P.x + P.w * from, P.y, P.w * (to2 - from), P.h);
      g.clip();
      g.fillStyle = c.paper;
      g.fillRect(P.x, P.y, P.w, P.h);
      g.globalAlpha = alpha;
      const pen = { g, o, c, b, narrow: o.narrow };
      pic.draw(pen);
      below(pen, pic, P, m, foot, t);
      g.restore();
    }
    g.strokeStyle = "#121212";
    g.lineWidth = 1.5;
    g.strokeRect(P.x, P.y, P.w, P.h);
  },
};

/** What moves by itself. */
const step = (o, dt, b) => {
  const k = still ? 1 : 1 - Math.exp(-dt * 13);
  const slow = still ? 9 : dt;
  // One slide after the other.
  o.wait = (o.wait ?? 0) - dt;
  if (o.queue > 0 && (o.wait <= 0 || still)) {
    do {
      o.queue--;
      o.wait = 0.075;
      if (o.seat < 2) {
        const h = gapOf(o.tiles);
        const l = roads(h).filter((i) => i !== o.back);
        o.back = h;
        o.tiles = slid(o.tiles, l[o.chance(l.length)]);
      } else {
        const h = o.seven.indexOf(0);
        const l = NET[h].filter((i) => i !== o.back);
        o.back = h;
        o.seven = exchanged(o.seven, h, l[o.chance(l.length)]);
      }
    } while (still && o.queue > 0);
  }
  // A round is slow enough to be followed.
  while (o.road.length && (o.wait <= 0 || still)) {
    o.wait = 0.32;
    o.seven = exchanged(o.seven, o.seven.indexOf(0), o.road.shift());
  }
  for (let v = 1; v < 16; v++) {
    const i = o.tiles.indexOf(v);
    o.place[v] = [mix(o.place[v][0], i % 4, k), mix(o.place[v][1], Math.floor(i / 4), k)];
  }
  const all = [...Array(COUNT).keys()];
  // The list says which thread stands at each place; the ends say where each thread goes.
  const mid = all.map((i) => o.first.indexOf(i));
  const end = mid.map((i) => o.second.indexOf(i));
  o.ends = o.ends ? o.ends.map((x, i) => mix(x, mid[i], k)) : mid;
  o.ends2 = o.ends2 ? o.ends2.map((x, i) => mix(x, end[i], k)) : end;
  o.two += clamp((o.twice ? 0.5 : 1) - o.two, -slow, slow);
  o.bent += clamp(o.bending - o.bent, -slow, slow);
  o.settled = [...mid.map((x, i) => x - o.ends[i]), ...end.map((x, i) => x - o.ends2[i])].every((x) => Math.abs(x) < 0.06);
  if (o.play) {
    const q = o.play;
    q.t = Math.min(1, q.t + slow / 1.5);
    const t = ease(q.t);
    if (q.over) {
      const c = Math.cos(Math.PI * t);
      [o.a, o.b] = q.from.map(([x, y]) => [x, y * c]);
    } else [o.a, o.b] = q.from.map((v, i) => v.map((x, j) => mix(x, q.to[i][j], t)));
    if (q.t >= 1) o.play = null;
  }
  o.far += clamp(o.farTo - o.far, -slow * 0.24, slow * 0.24);
  o.like += clamp(o.likeTo - o.like, -slow * 0.7, slow * 0.7);
  const to = o.seven.map((v, i) => [v, places.at({ x: 0, y: 0, w: b.w, h: b.h }, i)]);
  o.spot ??= [];
  to.forEach(([v, [x, y]]) => {
    const now = [x / b.w, y / b.h];
    o.spot[v] = o.spot[v] ? o.spot[v].map((s, i) => mix(s, now[i], k)) : now;
  });
};

/** The sign, and what there is to say about it. */
const below = ({ g, o, c, narrow }, pic, P, m, foot, t) => {
  const y = P.y + P.h - m - foot / 2 + (narrow ? 8 : 14);
  const px = narrow ? 14 : 19;
  if (pic === places) {
    // Here it is not one of two, but one of six.
    const now = places.classOf(o);
    const r = narrow ? 13 : 21;
    const wide = Math.min(P.w - 2 * m, r * 2.7 * 6);
    for (let i = 0; i < 6; i++) {
      const x = P.x + P.w / 2 + ((i - 2.5) * wide) / 6;
      dot(g, x, y - px * 0.6, r, i === now ? RED : c.paper, c.ink, 2);
      word(g, "ABCDEF"[i], x, y - px * 0.6 + r * 0.36, r, i === now ? "#FFFFFF" : c.ink, 500);
    }
    word(g, "which of the six classes", P.x + P.w / 2, y + r + px * 0.75, px * 0.85, c.ink);
  } else {
    const l = narrow ? 17 : 32;
    const x = P.x + m + l;
    const w = narrow ? 7 : 13;
    g.fillStyle = RED;
    const s = pic.sign(o);
    if (s === null) word(g, "?", x, y + l * 0.62, l * 1.9, RED, 500);
    else if (s) {
      g.fillRect(x - l, y - w / 2, 2 * l, w);
      const up = l * (1 - t);
      if (up > 0.5) g.fillRect(x - w / 2, y - up, w, 2 * up);
    } else if (!(pic === band)) {
      g.beginPath();
      g.arc(x, y, l - w / 2, 0, TAU);
      g.strokeStyle = RED;
      g.lineWidth = w;
      g.stroke();
    }
    const lines = pic.lines(o);
    const X = x + l + (narrow ? 16 : 30);
    lines.forEach((s, i) => word(g, s, X, y + (i - (lines.length - 1) / 2) * px * 1.35 + px * 0.34, px, c.ink, i === lines.length - 1 && lines.length > 1 ? 500 : 400, "left", P.x + P.w - m - X));
  }
  if (pic.hint) hint(g, `sign${o.seat}`, pic.hint, P.x + P.w - m, P.y + (narrow ? 11 : 20), 1, c.ink, `500 ${narrow ? 12 : 15}px ${FACE}`, "right");
};
