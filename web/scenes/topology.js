// The subject of topology: a square whose opposite sides belong together. Every picture is painted on the square,
// and the ring beside it shows the same painting. Nothing is drawn on the ring that the square does not know.
import CLOUD from "./cloud.json";
import { clamp, ease, hint, mix, past, seg, still, used } from "./engine.js";

const BACK = "#A12A1D";
const INK = "#FFF2DF";
const YEL = "#FFCE45";
const SKY = "#9ED8F0";
const DARK = "#3D0B07";
const LINE = "#7C1D12";
const BLUE = "#1C5A85";
const PAPER = "#FCE9CE";
const TONES = ["#F9DDB8", "#F3C894", "#FBEBD3", "#EDB477", "#F6D3A4", "#E8A567"];
const SEVEN = ["#FFCE45", "#9ED8F0", "#FFF2DF", "#E58A5A", "#6FAE8E", "#D9A5C7", "#B9B4E3"];
const FACE = "Zilla, serif";
const TAU = 2 * Math.PI;
/** The painting has this many pixels on each side. */
const T = 480;

// ── The world ────────────────────────────────────────────────────────────────────────────────
export const wrap = (x) => x - Math.floor(x);
/** The shorter way round, from −½ to ½. */
export const short = (x) => x - Math.round(x);
/** How high the land is; it agrees on opposite sides. */
const land = (x, y) =>
  Math.sin(TAU * (x + 0.1)) * Math.cos(TAU * (y - 0.05)) + 0.6 * Math.sin(TAU * (2 * x - y + 0.3)) + 0.45 * Math.cos(TAU * (x + 2 * y)) + 0.25 * Math.sin(TAU * (3 * x + 2 * y + 0.2));

// ── Countries ────────────────────────────────────────────────────────────────────────────────
/** Divisions of the square into polygons: corners on a grid that may be shaken a little, and countries as lists of corners. */
export const DIVISIONS = {
  quads: { n: 4, m: 3, room: 0.3, faces: (n, m) => cells(n, m).map(([i, j]) => [[i, j], [i + 1, j], [i + 1, j + 1], [i, j + 1]]) },
  tris: { n: 4, m: 3, room: 0.15, faces: (n, m) => cells(n, m).flatMap(([i, j]) => [[[i, j], [i + 1, j], [i + 1, j + 1]], [[i, j], [i + 1, j + 1], [i, j + 1]]]) },
  hexes: { n: 6, m: 4, room: 0.28, faces: (n, m) => cells(n, m).filter(([i, j]) => (i + j) % 2 === 0).map(([i, j]) => [[i, j], [i + 1, j], [i + 2, j], [i + 2, j + 1], [i + 1, j + 1], [i, j + 1]]) },
};
const cells = (n, m) => [...Array(n * m).keys()].map((k) => [k % n, Math.floor(k / n)]);
/** Corners, edges and countries, counted from the lists. */
export const count = (d) => {
  const at = (i, j) => (((i % d.n) + d.n) % d.n) + d.n * (((j % d.m) + d.m) % d.m);
  const V = new Set();
  const E = new Set();
  const F = d.faces(d.n, d.m);
  F.forEach((f) =>
    f.forEach(([i, j], k) => {
      const [a, b] = f[(k + 1) % f.length];
      V.add(at(i, j));
      // An edge is known by its beginning and its direction, whichever country it is seen from.
      E.add(a > i || (a === i && b > j) ? `${at(i, j)}>${a - i},${b - j}` : `${at(a, b)}>${i - a},${j - b}`);
    }));
  return [V.size, E.size, F.length];
};

// ── Seven countries ──────────────────────────────────────────────────────────────────────────
/** The country of a point: the nearest centre of a net of hexagons, of which the square holds seven. Also how far the border is. */
export const country = (x, y) => {
  const a = 3 * x + y;
  const b = 2 * y - x;
  let best = [9, 0];
  let next = 9;
  for (let i = Math.floor(a) - 1; i <= Math.floor(a) + 2; i++)
    for (let j = Math.floor(b) - 1; j <= Math.floor(b) + 2; j++) {
      const [s, t] = [a - i, b - j];
      const d = s * s + s * t + t * t;
      if (d < best[0]) [next, best] = [best[0], [d, i + 3 * j]];
      else if (d < next) next = d;
    }
  return [((best[1] % 7) + 7) % 7, next - best[0]];
};
/** The centre of the hexagon (a, b). */
const centre = (a, b) => [(2 * a - b) / 7, (a + 3 * b) / 7];
const BESIDE = [[1, 0], [0, 1], [-1, 1], [-1, 0], [0, -1], [1, -1]];

// ── Pieces ───────────────────────────────────────────────────────────────────────────────────
/** How the square falls apart along marked cells: a number for each cell, 0 on the cut, and the sizes of the pieces. */
export const pieces = (cut, n) => {
  const id = new Int32Array(n * n);
  const sizes = [];
  for (let s = 0; s < n * n; s++) {
    if (cut[s] || id[s]) continue;
    const k = sizes.push(0);
    const todo = [s];
    id[s] = k;
    while (todo.length) {
      const c = todo.pop();
      sizes[k - 1]++;
      const [x, y] = [c % n, Math.floor(c / n)];
      for (const q of [((x + 1) % n) + y * n, ((x + n - 1) % n) + y * n, x + ((y + 1) % n) * n, x + ((y + n - 1) % n) * n])
        if (!cut[q] && !id[q]) {
          id[q] = k;
          todo.push(q);
        }
    }
  }
  return { id, sizes };
};

// ── Maps of the ring in itself ───────────────────────────────────────────────────────────────
export const MAPS = { cat: [2, 1, 1, 1], quarter: [0, -1, 1, 0], turn: [0, -1, 1, -1], half: [-1, 0, 0, -1], wild: [-2, 1, 1, -1], shift: [1, 0, 0, 1] };
export const least = ([a, b, c, d]) => Math.abs((1 - a) * (1 - d) - b * c);
/** Where a point goes, in the plane: the table, a shift, and a push that is the same in every square. */
export const image = ([a, b, c, d], push, x, y) => [
  a * x + b * y + 0.17 + push * (0.24 * Math.sin(TAU * (y + 0.13)) + 0.13 * Math.sin(TAU * (x + 2 * y + 0.4))),
  c * x + d * y + 0.11 + push * (0.24 * Math.sin(TAU * (x + 0.27)) + 0.13 * Math.sin(TAU * (2 * x - y + 0.1))),
];
/** The points at rest, and the curves on which one coordinate is, on a net of small triangles. */
export const atRest = (A, push, n = 84) => {
  const G = [];
  const e = 0.0137;
  for (let j = 0; j <= n; j++)
    for (let i = 0; i <= n; i++) {
      const [x, y] = [i / n + e, j / n + e];
      const f = image(A, push, x, y);
      G.push([f[0] - x, f[1] - y, x, y]);
    }
  const points = [];
  const curves = [[], []];
  const tri = (p, q, r) => {
    for (const k of [0, 1]) {
      const lo = Math.ceil(Math.min(p[k], q[k], r[k]));
      const hi = Math.floor(Math.max(p[k], q[k], r[k]));
      for (let m = lo; m <= hi; m++) {
        const s = [];
        for (const [a, b] of [[p, q], [q, r], [r, p]])
          if (a[k] < m !== b[k] < m) {
            const t = (m - a[k]) / (b[k] - a[k]);
            s.push(a[2] + t * (b[2] - a[2]), a[3] + t * (b[3] - a[3]));
          }
        if (s.length === 4) curves[k].push(s);
      }
    }
    const D = (q[0] - p[0]) * (r[1] - p[1]) - (r[0] - p[0]) * (q[1] - p[1]);
    if (!D) return;
    for (let u = Math.ceil(Math.min(p[0], q[0], r[0])); u <= Math.max(p[0], q[0], r[0]); u++)
      for (let v = Math.ceil(Math.min(p[1], q[1], r[1])); v <= Math.max(p[1], q[1], r[1]); v++) {
        const s = ((u - p[0]) * (r[1] - p[1]) - (r[0] - p[0]) * (v - p[1])) / D;
        const t = ((q[0] - p[0]) * (v - p[1]) - (u - p[0]) * (q[1] - p[1])) / D;
        if (s >= 0 && t >= 0 && s + t < 1) points.push([wrap(p[2] + s * (q[2] - p[2]) + t * (r[2] - p[2])), wrap(p[3] + s * (q[3] - p[3]) + t * (r[3] - p[3]))]);
      }
  };
  for (let j = 0; j < n; j++)
    for (let i = 0; i < n; i++) {
      const s = i + j * (n + 1);
      tri(G[s], G[s + 1], G[s + n + 2]);
      tri(G[s], G[s + n + 2], G[s + n + 1]);
    }
  return { points, curves };
};

// ── Closed ways that cross ───────────────────────────────────────────────────────────────────
export const YELLOW = [[1, 0], [2, 1], [1, 1], [3, 1]];
export const BLUES = [[0, 1], [1, 2], [1, -1], [1, 3]];
/** A closed way with the numbers p and q, pulled about by `bend`. */
export const way = ([p, q], from, bend, phase, n = 200) => [...Array(n + 1).keys()].map((i) => {
  const t = i / n;
  const l = Math.hypot(p, q);
  const s = bend * (Math.sin(TAU * (2 * t + phase)) + 0.7 * Math.sin(TAU * (3 * t - phase)));
  return [from[0] + p * t - (q / l) * s, from[1] + q * t + (p / l) * s];
});
/** The places where two ways cross on the ring. */
export const crossings = (a, b) => {
  const out = [];
  for (let i = 0; i + 1 < a.length; i++)
    for (let j = 0; j + 1 < b.length; j++) {
      const [p, q] = [a[i], a[i + 1]];
      const sx = Math.round(p[0] - b[j][0]);
      const sy = Math.round(p[1] - b[j][1]);
      const rx = b[j][0] + sx - p[0];
      const ry = b[j][1] + sy - p[1];
      if (Math.abs(rx) > 0.12 || Math.abs(ry) > 0.12) continue;
      const [ux, uy] = [q[0] - p[0], q[1] - p[1]];
      const [vx, vy] = [b[j + 1][0] - b[j][0], b[j + 1][1] - b[j][1]];
      const D = ux * vy - uy * vx;
      if (!D) continue;
      const t = (rx * vy - ry * vx) / D;
      const u = (rx * uy - ry * ux) / D;
      if (t >= 0 && t < 1 && u >= 0 && u < 1) out.push([wrap(p[0] + t * ux), wrap(p[1] + t * uy)]);
    }
  return out;
};

// ── A cloud of points ────────────────────────────────────────────────────────────────────────
export const far = (p, q) => Math.max(Math.abs(short(p[0] - q[0])), Math.abs(short(p[1] - q[1])));
/** In how many pieces the cloud is, if points nearer than d are joined. */
export const clumps = (points, d) => {
  const up = points.map((_, i) => i);
  const root = (i) => (up[i] === i ? i : (up[i] = root(up[i])));
  points.forEach((p, i) => points.forEach((q, j) => j < i && far(p, q) < d && (up[root(i)] = root(j))));
  return points.filter((_, i) => root(i) === i).length;
};

// ── Drawing ──────────────────────────────────────────────────────────────────────────────────
const label = (g, text, x, y, px, colour = INK, weight = 400, align = "center", room = Infinity) => {
  g.font = `${weight} ${px}px ${FACE}`;
  const wide = g.measureText(text).width;
  if (wide > room) g.font = `${weight} ${(px * room) / wide}px ${FACE}`;
  g.textAlign = align;
  g.textBaseline = "alphabetic";
  g.fillStyle = colour;
  g.fillText(text, x, y);
};
const trace = (g, points) => {
  g.beginPath();
  points.forEach((q, i) => (i ? g.lineTo(q[0], q[1]) : g.moveTo(q[0], q[1])));
};
const line = (g, points, colour, width, dash = []) => {
  trace(g, points);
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
  g.fillStyle = colour;
  g.fill();
  if (!rim) return;
  g.strokeStyle = rim;
  g.lineWidth = wide;
  g.stroke();
};
const faded = (g, alpha, f) => {
  if (alpha <= 0.01) return;
  g.save();
  g.globalAlpha *= Math.min(1, alpha);
  f();
  g.restore();
};
const rgb = (hex) => [1, 3, 5].map((i) => parseInt(hex.slice(i, i + 2), 16));
/** From the world to the painting; upwards is up. */
const at = ([x, y]) => [x * T, (1 - y) * T];

/** A painting of the square. What is drawn over a side comes in again on the other one. */
class Painting {
  constructor() {
    this.cv = document.createElement("canvas");
    this.cv.width = this.cv.height = T;
    this.g = this.cv.getContext("2d", { willReadFrequently: true });
    this.key = null;
  }
  /** Paints anew if `key` is new, or always if it is undefined. */
  paint(key, f) {
    if (key !== undefined && key === this.key) return this;
    this.key = key;
    this.data = null;
    this.g.setTransform(1, 0, 0, 1, 0, 0);
    this.g.globalAlpha = 1;
    f(this.g);
    return this;
  }
  pixels() {
    return (this.data ??= this.g.getImageData(0, 0, T, T).data);
  }
}
/** Draws something in all the copies that may reach into the square. */
const all = (g, f, reach = 1) => {
  for (let i = -reach; i <= reach; i++)
    for (let j = -reach; j <= reach; j++) {
      g.save();
      g.translate(i * T, j * T);
      f();
      g.restore();
    }
};
/** A long way on the square, piece by piece. */
const thread = (g, points, colour, width, rim = "") => {
  const cut = [[]];
  let shift = null;
  points.forEach((p, i) => {
    const s = [Math.floor(p[0]), Math.floor(p[1])];
    if (shift && (s[0] !== shift[0] || s[1] !== shift[1])) {
      // The step over the side belongs to both squares.
      cut.at(-1).push([p[0] - shift[0], p[1] - shift[1]]);
      cut.push([[points[i - 1][0] - s[0], points[i - 1][1] - s[1]]]);
    }
    shift = s;
    cut.at(-1).push([p[0] - s[0], p[1] - s[1]]);
  });
  for (const [c, w] of rim ? [[rim, width + 5], [colour, width]] : [[colour, width]]) cut.forEach((part) => part.length > 1 && line(g, part.map(at), c, w));
};
const spots = (g, points, r, colour, rim, wide = 4) => points.forEach((p) => {
  const [x, y] = at([wrap(p[0]), wrap(p[1])]);
  for (const i of [-T, 0, T]) for (const j of [-T, 0, T]) if (x + i > -r - 4 && x + i < T + r + 4 && y + j > -r - 4 && y + j < T + r + 4) dot(g, x + i, y + j, r, colour, rim, wide);
});

// ── The ring ─────────────────────────────────────────────────────────────────────────────────
const FAT = 0.44;
const TILT = 0.72;
/** For each pixel of a picture of the ring, which place of the square one sees there, and how light it is. */
const views = new Map();
const view = (w, h) => {
  const key = `${w},${h}`;
  if (views.has(key)) return views.get(key);
  const unit = Math.min(w / (2 * (1 + FAT)), h / (2 * (FAT + Math.sin(TILT)))) * 0.985;
  const [c, s] = [Math.cos(TILT), Math.sin(TILT)];
  const u = new Float32Array(w * h);
  const v = new Float32Array(w * h);
  const light = new Float32Array(w * h);
  const alpha = new Float32Array(w * h);
  for (let j = 0; j < h; j++)
    for (let i = 0; i < w; i++) {
      const x = (i + 0.5 - w / 2) / unit;
      const y = (h / 2 - j - 0.5) / unit;
      let d = 1.6;
      let near = 9;
      let hit = null;
      for (let k = 0; k < 70 && d > -1.7; k++) {
        const Y = y * c + d * s;
        const Z = d * c - y * s;
        const r = Math.hypot(x, Z) - 1;
        const gap = Math.hypot(r, Y) - FAT;
        if (gap < near) {
          near = gap;
          hit = [x, Y, Z, r];
        }
        if (gap < 0.001) break;
        d -= Math.max(gap, 0.001);
      }
      const a = clamp(1 - (near * unit) / 1.1);
      if (!a) continue;
      const q = i + j * w;
      const [X, Y, Z, r] = hit;
      const o = r + 1 || 1e-9;
      const l = Math.hypot(r, Y) || 1;
      // The light comes from the upper left, from the side of the reader.
      const n = [((r / l) * X) / o, Y / l, ((r / l) * Z) / o];
      u[q] = Math.atan2(X, Z) / TAU + 0.5;
      v[q] = Math.atan2(Y, r) / TAU + 0.5;
      light[q] = 0.5 + 0.56 * clamp(-0.36 * n[0] + 0.7 * n[1] + 0.62 * n[2]);
      alpha[q] = a;
    }
  const cv = document.createElement("canvas");
  cv.width = w;
  cv.height = h;
  const g = cv.getContext("2d");
  const made = { w, h, u, v, light, alpha, cv, g, img: g.createImageData(w, h) };
  if (views.size > 14) views.delete(views.keys().next().value);
  views.set(key, made);
  return made;
};
/** The ring with a painting on it, turned by `phase` rounds. */
const ring = (g, d, painting, x, y, w, h, phase) => {
  const m = view(Math.max(8, Math.round(w * Math.min(d, 1.6))), Math.max(8, Math.round(h * Math.min(d, 1.6))));
  const from = painting.pixels();
  const to = m.img.data;
  for (let q = 0, n = m.w * m.h; q < n; q++) {
    const a = m.alpha[q];
    if (!a) continue;
    const X = Math.min(T - 1, Math.floor(wrap(m.u[q] + phase) * T));
    const Y = Math.min(T - 1, Math.floor((1 - m.v[q]) * T));
    const s = 4 * (X + Y * T);
    const l = m.light[q];
    to[4 * q] = from[s] * l;
    to[4 * q + 1] = from[s + 1] * l;
    to[4 * q + 2] = from[s + 2] * l;
    to[4 * q + 3] = 255 * a;
  }
  m.g.putImageData(m.img, 0, 0);
  g.drawImage(m.cv, x, y, w, h);
};
/** The square on its way to the tube (t from 0 to 1) and to the ring (t from 1 to 2). */
const rolled = (g, painting, cx, cy, size, w, t) => {
  const [t1, t2] = [Math.max(1e-4, ease(clamp(t))), Math.max(1e-4, ease(clamp(t - 1)))];
  const unit = Math.min(w / (2 * (1 + FAT)), size / (2 * (FAT + Math.sin(TILT)))) * 0.985;
  const flat = size / unit;
  const W = mix(flat, TAU, clamp(0.5 * t1 * 0.6 + t2));
  const H = mix(flat, TAU * FAT, t1);
  const wide = Math.min(1, w / unit / W + t2);
  const tilt = TILT * ease(clamp(t / 1.4));
  const rho = H / (TAU * t1);
  const P = (W * wide) / (TAU * t2);
  const place = (a, b) => {
    const f = TAU * (b - 0.5) * t1;
    const out = rho * (Math.cos(f) - 1);
    const h = TAU * (a - 0.5) * t2;
    const [X, Y, Z] = [(P + out) * Math.sin(h), rho * Math.sin(f), (P + out) * Math.cos(h) - P + t2];
    return [X, Y * Math.cos(tilt) - Z * Math.sin(tilt), Y * Math.sin(tilt) + Z * Math.cos(tilt)];
  };
  const [n, m] = [128, 84];
  const net = [];
  for (let j = 0; j <= m; j++) for (let i = 0; i <= n; i++) net.push(place(i / n, j / m));
  const px = painting.pixels();
  const quads = [];
  for (let j = 0; j < m; j++)
    for (let i = 0; i < n; i++) {
      const [p, q, r, s] = [net[i + j * (n + 1)], net[i + 1 + j * (n + 1)], net[i + 1 + (j + 1) * (n + 1)], net[i + (j + 1) * (n + 1)]];
      const a = [r[0] - p[0], r[1] - p[1], r[2] - p[2]];
      const b = [s[0] - q[0], s[1] - q[1], s[2] - q[2]];
      const e = [a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0]];
      const l = Math.hypot(...e) || 1;
      const side = e[2] < 0 ? -1 : 1;
      const lit = mix(1, 0.5 + 0.56 * clamp((side * (-0.36 * e[0] + 0.55 * e[1] + 0.75 * e[2])) / l) - (side < 0 ? 0.18 : 0), clamp(t * 2));
      const k = 4 * (Math.floor(((i + 0.5) / n) * T) + Math.floor((1 - (j + 0.5) / m) * T) * T);
      quads.push([p[2] + q[2] + r[2] + s[2], [p, q, r, s], `rgb(${px[k] * lit},${px[k + 1] * lit},${px[k + 2] * lit})`]);
    }
  quads.sort((a, b) => a[0] - b[0]);
  g.lineWidth = 1;
  g.lineJoin = "round";
  for (const [, c, colour] of quads) {
    trace(g, c.map(([x, y]) => [cx + x * unit, cy - y * unit]));
    g.closePath();
    g.fillStyle = g.strokeStyle = colour;
    g.fill();
    g.stroke();
  }
};

/** The square with its sides: those that belong together have one colour. */
const square = (g, painting, b) => {
  g.imageSmoothingQuality = "high";
  g.drawImage(painting.cv, b.x, b.y, b.s, b.s);
  const [x, y, s] = [b.x, b.y, b.s];
  [[YEL, [[x, y], [x, y + s]]], [YEL, [[x + s, y], [x + s, y + s]]], [SKY, [[x, y], [x + s, y]]], [SKY, [[x, y + s], [x + s, y + s]]]].forEach(([c, p]) => line(g, p, c, 4));
};

const YEARS = [1813, 1857, 1890, 1895, 1914, 1920, 1931, 2003, 2022];
const GOLD = (Math.sqrt(5) - 1) / 2;
const HOME = [0.3, 0.35];
const wavy = (a, b, n = 40, k = 0.05) => [...Array(n + 1).keys()].map((i) => {
  const t = i / n;
  const s = k * Math.sin(TAU * t) * Math.sin(Math.PI * t);
  return [mix(a[0], b[0], t) - (b[1] - a[1]) * s, mix(a[1], b[1], t) + (b[0] - a[0]) * s];
});
/** A way with 121 points, equally far from one another. */
const even = (p, n = 120) => {
  const l = [0];
  for (let i = 1; i < p.length; i++) l.push(l[i - 1] + Math.hypot(p[i][0] - p[i - 1][0], p[i][1] - p[i - 1][1]));
  let k = 1;
  return [...Array(n + 1).keys()].map((i) => {
    const s = (l.at(-1) * i) / n;
    while (k < p.length - 1 && l[k] < s) k++;
    const t = clamp((s - l[k - 1]) / (l[k] - l[k - 1] || 1));
    return [mix(p[k - 1][0], p[k][0], t), mix(p[k - 1][1], p[k][1], t)];
  });
};

export default {
  setup() {
    const o = this;
    Object.assign(o, {
      seat: 0, roll: 0, rollTo: 0, at: [0.35, 0.4], trail: [], free: true,
      kind: "quads", shake: {}, lines: [], cutKey: 0, pick: -1,
      way: even(wavy(HOME, [HOME[0] + 1, HOME[1]])), wayTo: null, wayT: 1, pull: null,
      spot: [0.97, 0.62], slope: GOLD, rounds: 5, shownRounds: 5,
      map: "cat", x: [0.62, 0.28], push: 0.35, thick: 0.45, spin: 0.5, lean: 0.95, along: 3, round: 1, near: 0.17, yellow: 0, blue: 0,
      paint: new Painting(), side: new Painting(), small: [...Array(6)].map(() => new Painting()), plot: null, bar: null,
    });
    let seed = 7;
    o.chance = () => {
      seed = (seed + 0x6d2b79f5) | 0;
      let t = Math.imul(seed ^ (seed >>> 15), 1 | seed);
      t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
      return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
    };
    o.jolt = (kind, k = 0.7) => {
      const { n, m, room } = DIVISIONS[kind];
      o.shake[kind] = [...Array(n * m)].map(() => [0, 0].map(() => k * room * (2 * o.chance() - 1)));
      o.jolts = (o.jolts ?? 0) + 1;
    };
    Object.keys(DIVISIONS).forEach((k) => o.jolt(k));
    o.division = (kind) => {
      o.kind = kind;
      o.jolts++;
    };
    o.cut = (l) => {
      if (o.lines.length > 5) o.lines = [];
      o.lines.push(l);
      o.cutKey++;
    };
    /** Another way in the place of the one that is there; if both have the same ends, it is pulled over. */
    o.lay = (w) => {
      const next = even(w);
      const same = o.way && Math.hypot(o.way.at(-1)[0] - next.at(-1)[0], o.way.at(-1)[1] - next.at(-1)[1]) < 0.01;
      o.wayFrom = same ? o.way : next;
      o.wayTo = next;
      o.wayT = same && !still ? 0 : 1;
      if (!same || still) o.way = next;
    };
    o.further = (dx, dy) => {
      const end = o.wayTo?.at(-1) ?? o.way.at(-1);
      const to = [end[0] + dx, end[1] + dy];
      const old = o.wayTo ?? o.way;
      if (Math.abs(to[0] - HOME[0]) > 2.1 || Math.abs(to[1] - HOME[1]) > 2.1) return o.lay(wavy(HOME, [HOME[0] + dx, HOME[1] + dy]));
      return o.lay([...old, ...wavy(end, to).slice(1)]);
    };
    const numbers = () => (o.wayTo ?? o.way).at(-1).map((v, i) => Math.round(v - HOME[i]));
    o.numbers = numbers;
    const corner = (a, b) => o.lay([...wavy(HOME, [HOME[0] + a[0], HOME[1] + a[1]], 40, 0.03), ...wavy([HOME[0] + a[0], HOME[1] + a[1]], [HOME[0] + a[0] + b[0], HOME[1] + a[1] + b[1]], 40, 0.03).slice(1)]);
    const curve = (y0, across) => [...Array(61).keys()].map((i) => {
      const t = i / 60;
      const s = y0 + 0.05 * Math.sin(TAU * (t + y0)) + 0.03 * Math.sin(TAU * (2 * t + 0.3));
      return across ? [t, s] : [s, t];
    });
    const glue = (p, q) => Object.assign(o, { along: p, round: q });
    const act = {
      roll: () => (o.rollTo = 2),
      flat: () => (o.rollTo = 0),
      quads: () => o.division("quads"),
      tris: () => o.division("tris"),
      hexes: () => o.division("hexes"),
      jolt: () => o.jolt(o.kind, 1),
      across: () => o.cut(curve(0.3 + 0.12 * (o.lines.length % 5), true)),
      up: () => o.cut(curve(0.55 + 0.1 * (o.lines.length % 4), false)),
      circle: () => {
        const c = [0.18 + 0.23 * (o.lines.length % 4), 0.8 - 0.27 * (o.lines.length % 3)];
        o.cut([...Array(41).keys()].map((i) => [c[0] + 0.11 * Math.cos((TAU * i) / 40), c[1] + 0.11 * Math.sin((TAU * i) / 40)]));
      },
      mend: () => {
        o.lines = [];
        o.cutKey++;
      },
      right: () => o.further(1, 0),
      top: () => o.further(0, 1),
      tight: () => o.lay([HOME, HOME.map((v, i) => v + numbers()[i])]),
      reel: () => o.lay(wavy(HOME, [HOME[0] + 1, HOME[1]])),
      both: () => corner([1, 0], [0, 1]),
      other: () => corner([0, 1], [1, 0]),
      on: () => (o.rounds = Math.min(140, Math.ceil(o.rounds * 1.6))),
      third: () => Object.assign(o, { slope: 2 / 3, rounds: 3, shownRounds: 0 }),
      gold: () => Object.assign(o, { slope: GOLD, rounds: 5, shownRounds: 0 }),
      lone: () => glue(1, 0),
      ltwo: () => glue(2, 1),
      lthree: () => glue(3, 1),
      lfive: () => glue(5, 1),
      lother: () => glue(5, 2),
      yellow: () => (o.yellow = (o.yellow + 1) % YELLOW.length),
      blue: () => (o.blue = (o.blue + 1) % BLUES.length),
      once: () => Object.assign(o, { yellow: 0, blue: 0 }),
    };
    o.el.addEventListener("click", (e) => {
      const key = e.target.closest?.("[data-do]")?.dataset.do;
      if (key in MAPS) o.map = key;
      act[key]?.();
    });

    const point = (e) => {
      const b = o.cv.getBoundingClientRect();
      return [e.clientX - b.left, e.clientY - b.top];
    };
    const onBar = (q) => o.bar && Math.abs(q[1] - o.bar.y) < 24 && q[0] > o.bar.x - 16 && q[0] < o.bar.x + o.bar.w + 16;
    const inside = (q, m = 0) => o.plot && q[0] > o.plot.x - m && q[0] < o.plot.x + o.plot.w + m && q[1] > o.plot.y - m && q[1] < o.plot.y + o.plot.h + m;
    /** The place in the world, not yet brought back into the square. */
    const world = (q) => [(q[0] - o.plot.x) / o.plot.w, 1 - (q[1] - o.plot.y) / o.plot.h];
    const slide = (q) => {
      const t = clamp((q[0] - o.bar.x) / o.bar.w);
      o.bar.set(t);
      used[`topology${o.seat}`] = true;
    };
    o.cv.addEventListener("pointerdown", (e) => {
      const q = point(e);
      if (onBar(q)) {
        o.held = "bar";
        slide(q);
      } else if (inside(q)) {
        const x = world(q);
        const s = o.seat;
        if (s === 0 && o.rollTo === 0) {
          o.held = "walk";
          o.free = false;
          // The dot runs to the finger by the shorter way.
          o.aim = [o.at[0] + short(x[0] - o.at[0]), o.at[1] + short(x[1] - o.at[1])];
        } else if (s === 1) {
          const { n, m } = DIVISIONS[o.kind];
          const all = o.shake[o.kind].map((d, k) => [k, far([(k % n + d[0]) / n, (Math.floor(k / n) + d[1]) / m], x)]).sort((a, b) => a[1] - b[1]);
          if (all[0][1] < 0.09) {
            o.held = "corner";
            o.which = all[0][0];
          }
        } else if (s === 2) {
          o.held = "cut";
          o.drawn = [x];
        } else if (s === 3) o.pick = country(...x)[0];
        else if (s === 4) {
          o.held = "thread";
          o.pull = [HOME];
          o.last = q;
        } else if (s === 5) {
          o.held = "spot";
          o.spot = x;
        } else if (s === 6) {
          o.held = "x";
          o.x = x;
        } else if (s === 7) {
          o.held = "turn";
          o.last = q;
        }
      }
      if (s0(o)) used[`topology${o.seat}`] = true;
      if (!o.held) return;
      o.cv.setPointerCapture(e.pointerId);
      e.preventDefault();
    });
    const s0 = (c) => c.held || c.pick >= 0;
    o.cv.addEventListener("pointermove", (e) => {
      const q = point(e);
      if (!o.held) {
        o.cv.style.cursor = onBar(q) ? "ew-resize" : !inside(q) ? "" : o.seat === 3 ? "pointer" : o.seat === 2 || o.seat === 4 ? "crosshair" : [0, 1, 5, 6, 7].includes(o.seat) ? "grab" : "";
        return;
      }
      if (o.held === "bar") return slide(q);
      if (o.held === "turn") {
        o.spin += (q[0] - o.last[0]) / 150;
        o.lean = clamp(o.lean + (q[1] - o.last[1]) / 200, 0.05, 1.5);
        o.last = q;
        return;
      }
      if (o.held === "thread") {
        // In the plane of copies; the way cannot leave the part that is shown.
        o.pull.push(o.plane(q));
        return;
      }
      const x = world(q);
      if (o.held === "walk") o.aim = [o.at[0] + short(x[0] - o.at[0]), o.at[1] + short(x[1] - o.at[1])];
      if (o.held === "corner") {
        const { n, m, room } = DIVISIONS[o.kind];
        const k = o.which;
        o.shake[o.kind][k] = [clamp(short(x[0] - (k % n) / n) * n, -room, room), clamp(short(x[1] - Math.floor(k / n) / m) * m, -room, room)];
        o.jolts++;
      }
      if (o.held === "cut") o.drawn.push(x);
      if (o.held === "spot") o.spot = x;
      if (o.held === "x") o.x = x;
    });
    const end = () => {
      if (o.held === "cut" && o.drawn.length > 3) {
        // The end goes to the beginning by the shorter way, also over a side.
        const [a, b] = [o.drawn[0], o.drawn.at(-1)];
        const long = o.drawn.reduce((s, p, i) => (i ? s + Math.hypot(p[0] - o.drawn[i - 1][0], p[1] - o.drawn[i - 1][1]) : 0), 0);
        const to = [b[0] - short(b[0] - a[0]), b[1] - short(b[1] - a[1])];
        if (long > 0.12) o.cut([...o.drawn, to]);
      }
      if (o.held === "thread" && o.pull.length > 3) {
        const e = o.pull.at(-1);
        o.lay([...o.pull, [HOME[0] + Math.round(e[0] - HOME[0]), HOME[1] + Math.round(e[1] - HOME[1])]]);
      }
      if (o.held === "walk") o.aim = null;
      o.held = o.drawn = o.pull = null;
    };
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
    const seat = Math.round(p);
    if (seat !== o.seat) {
      o.seat = seat;
      o.held = null;
      o.since = ms;
    }
    o.turn = still ? 0.06 : ms / 26000;
    const slow = still ? 9 : dt * 0.75;
    o.roll += clamp(o.rollTo - o.roll, -slow, slow);
    g.setTransform(o.d, 0, 0, o.d, 0, 0);
    g.fillStyle = BACK;
    g.fillRect(0, 0, o.w, o.h);
    o.plot = o.bar = null;
    const { x, y, w, h } = o.r;
    const top = o.narrow ? 0 : 58;
    const px = o.narrow ? 14 : 18;
    const foot = [6, 7, 9].includes(seat) ? (o.narrow ? 40 : 58) : 0;
    const box = { x, y: y + top, w, h: h - top - foot };
    const pen = { g, o, p, ms, dt, narrow: o.narrow, px };
    if (!o.narrow) faded(g, Math.min(seg(p, 0.5, 1), 1 - seg(p, 9.4, 9.9)), () => timeline(pen, x, y + 4, w));
    // One picture goes before the next one comes, since both use the same painting.
    const alpha = clamp(1.35 - 2.7 * Math.abs(seat - p));
    faded(g, alpha, () => [walk, sums, cuts, seven, threads, near, maps, fibres, glued, cloud, cross, family, family][Math.min(12, seat)](pen, box, { x, y: y + h - foot + (o.narrow ? 16 : 26), w }));
  },
};

// ── The years, drawn to scale ────────────────────────────────────────────────────────────────
const timeline = ({ g, p }, x, y, w) => {
  const place = (year) => x + 24 + ((w - 48) * (year - 1813)) / (2022 - 1813);
  line(g, [[place(1813), y], [place(2022), y]], INK, 1.3);
  YEARS.forEach((year) => dot(g, place(year), y, 3, INK));
  const k = clamp(p - 1, 0, YEARS.length - 1);
  const i = Math.floor(k);
  const now = mix(YEARS[i], YEARS[Math.min(YEARS.length - 1, i + 1)], ease(k - i));
  dot(g, place(now), y, 8, YEL);
  label(g, String(Math.round(now)), place(now), y + 32, 21, YEL, 600);
};
/** Something to slide between two ends. */
const knob = ({ g, o, narrow }, f, text, value, set) => {
  const px = narrow ? 14 : 17;
  g.font = `400 ${px}px ${FACE}`;
  const side = Math.min(f.w * 0.52, g.measureText(text).width + 24);
  const b = { x: f.x + side, y: f.y, w: f.w - side - 14, set };
  o.bar = b;
  label(g, text, f.x, f.y + 5, px, INK, 400, "left", side - 18);
  line(g, [[b.x, b.y], [b.x + b.w, b.y]], "#D98A74", 3);
  line(g, [[b.x, b.y], [b.x + b.w * value, b.y]], YEL, 5);
  dot(g, b.x + b.w * value, b.y, narrow ? 10 : 11, YEL, DARK, 1.5);
};
const say = ({ g, o, narrow }, text, x, y, colour = INK) => hint(g, `topology${o.seat}`, text, x, y, 1, colour, `600 ${narrow ? 14 : 16}px ${FACE}`);

const under = (pen, sq, text) => say(pen, text, sq.x + sq.s / 2, sq.y + sq.s + (pen.narrow ? 20 : 26));

/** The square on the left, and on the right the ring with the same painting; below the ring there is room for words. */
const both = (pen, b, painting, words = []) => {
  const { g, o, px, narrow } = pen;
  const s = Math.min(b.h - (narrow ? 0 : 8), b.w * 0.61);
  const sq = { x: b.x + 2, y: b.y + (b.h - s) / 2, s };
  square(g, painting, sq);
  o.plot = { x: sq.x, y: sq.y, w: s, h: s };
  const c = { x: sq.x + s + (narrow ? 12 : 26), w: b.w - s - (narrow ? 14 : 28) };
  const h = c.w * 0.76;
  const step = px * 1.55;
  const tall = h + 10 + words.length * step;
  const y = sq.y + Math.max(0, (s - tall) / 2);
  ring(g, o.d, painting, c.x, y, c.w, h, o.turn);
  words.forEach(([t, colour = INK, weight = 400, k = 1], i) => label(g, t, c.x + c.w / 2, y + h + 14 + (i + 0.8) * step, px * k, colour, weight, "center", c.w));
  return { sq, c: { ...c, y, h } };
};
let ground = null;
/** The land, seen from above, with lines of equal height. */
const soil = (g) => {
  if (!ground) {
    ground = new Painting().paint(0, (k) => {
      const img = k.createImageData(T, T);
      const col = ["#8FC3D6", "#B7DCE4", "#F7E3BE", "#EFC88F", "#E3A768", "#CE8250", "#FFF7EA"].map(rgb);
      for (let j = 0; j < T; j++)
        for (let i = 0; i < T; i++) {
          const h = land(i / T, 1 - j / T);
          const l = clamp((h + 1.35) / 0.52, 0, 6);
          const c = col[Math.floor(l)];
          img.data.set([...c, 255], 4 * (i + j * T));
        }
      k.putImageData(img, 0, 0);
    });
  }
  g.drawImage(ground.cv, 0, 0);
};

// ── Walking about ────────────────────────────────────────────────────────────────────────────
const walk = (pen, b) => {
  const { g, o, ms, dt, narrow } = pen;
  if (o.aim) {
    const k = 1 - Math.exp(-dt * 12);
    o.at = [mix(o.at[0], o.aim[0], k), mix(o.at[1], o.aim[1], k)];
  } else if (o.free && !still) {
    const t = ms / 1000;
    o.at = [o.at[0] + dt * 0.11, o.at[1] + dt * (0.05 + 0.09 * Math.sin(t / 2))];
  }
  const last = o.trail.at(-1);
  if (!last || Math.hypot(last[0] - o.at[0], last[1] - o.at[1]) > 0.008) o.trail.push([...o.at]);
  if (o.trail.length > 260) o.trail.shift();
  o.paint.paint(undefined, (k) => {
    soil(k);
    thread(k, [...o.trail, o.at], BACK, 5);
    spots(k, [o.at], 15, YEL, DARK, 5);
  });
  const s = Math.min(b.h - 40, b.w * 0.86);
  const cx = b.x + b.w / 2;
  const cy = b.y + (b.h - 30) / 2;
  if (o.roll < 0.001) {
    const sq = { x: cx - s / 2, y: cy - s / 2, s };
    square(g, o.paint, sq);
    o.plot = { x: sq.x, y: sq.y, w: s, h: s };
    say(pen, "Pull the dot over a side", cx, cy + s / 2 + (narrow ? 22 : 30));
  } else if (o.roll > 1.999) {
    const w = Math.min(b.w, (b.h - 20) / 0.76);
    ring(g, o.d, o.paint, cx - w / 2, cy - (w * 0.76) / 2, w, w * 0.76, 0);
  } else {
    const w = Math.min(b.w, (b.h - 20) / 0.76);
    rolled(g, o.paint, cx, cy, mix(s, w * 0.76, ease(clamp(o.roll))), w, o.roll);
  }
};

// ── Corners, edges, countries ────────────────────────────────────────────────────────────────
const divide = (k, kind, shake, discs) => {
  const { n, m, faces } = DIVISIONS[kind];
  const place = ([i, j]) => {
    const d = shake[(((i % n) + n) % n) + n * (((j % m) + m) % m)];
    return at([(i + d[0]) / n, (j + d[1]) / m]);
  };
  const list = faces(n, m);
  all(k, () => list.forEach((f, i) => {
    trace(k, f.map(place));
    k.closePath();
    k.fillStyle = TONES[(i * 5 + Math.floor(i / n) * 2) % 6];
    k.fill();
  }));
  all(k, () => list.forEach((f) => {
    trace(k, f.map(place));
    k.closePath();
    k.strokeStyle = LINE;
    k.lineWidth = 5;
    k.lineJoin = "round";
    k.stroke();
  }));
  all(k, () => cells(n, m).forEach((c) => {
    const [x, y] = place(c);
    if (discs > 0.02) {
      k.beginPath();
      k.arc(x, y, 30, 0, TAU);
      k.strokeStyle = `rgba(28,90,133,${discs})`;
      k.lineWidth = 6;
      k.stroke();
    }
    dot(k, x, y, 10, DARK);
  }));
};
const sums = (pen, b) => {
  const { o } = pen;
  const [V, E, F] = count(DIVISIONS[o.kind]);
  const discs = Math.round(20 * (o.p > 1.5 ? 1 : seg(past(o, "sum"), -60, 60))) / 20;
  o.paint.paint(`sums${o.kind}${o.jolts}${discs}`, (k) => divide(k, o.kind, o.shake[o.kind], discs));
  const { sq } = both(pen, b, o.paint, [[`${V} corners`], [`${E} edges`], [`${F} countries`], [`${V} − ${E} + ${F} = ${V - E + F}`, YEL, 600, 1.15]]);
  under(pen, sq, "Pull a corner");
};

// ── Scissors ─────────────────────────────────────────────────────────────────────────────────
const G = 150;
const cutTool = { cv: null };
const severed = (lines) => {
  if (!cutTool.cv) {
    cutTool.cv = document.createElement("canvas");
    cutTool.cv.width = cutTool.cv.height = G;
    cutTool.g = cutTool.cv.getContext("2d", { willReadFrequently: true });
    cutTool.out = document.createElement("canvas");
    cutTool.out.width = cutTool.out.height = G;
  }
  const { g: c, out } = cutTool;
  c.setTransform(1, 0, 0, 1, 0, 0);
  c.clearRect(0, 0, G, G);
  c.setTransform(G / T, 0, 0, G / T, 0, 0);
  lines.forEach((l) => thread(c, l, "#000", 9));
  const a = c.getImageData(0, 0, G, G).data;
  const { id, sizes } = pieces(Uint8Array.from({ length: G * G }, (_, i) => (a[4 * i + 3] > 90 ? 1 : 0)), G);
  // What is smaller than a few grains lies between two strokes of the scissors and is no piece.
  const order = sizes.map((s, i) => [s, i + 1]).filter(([s]) => s > 14).sort((p, q) => q[0] - p[0]).map(([, i]) => i);
  const h = out.getContext("2d");
  const img = h.createImageData(G, G);
  const col = [PAPER, SKY, YEL, "#6FAE8E", "#D9A5C7", "#B9B4E3", "#E58A5A"].map(rgb);
  for (let i = 0; i < G * G; i++) img.data.set([...(id[i] ? col[Math.max(0, order.indexOf(id[i])) % col.length] : rgb(DARK)), 255], 4 * i);
  h.putImageData(img, 0, 0);
  return { out, n: order.length };
};
const cuts = (pen, b) => {
  const { o } = pen;
  if (!o.shownTwo && o.p < 2.5 && past(o, "two") > 0) {
    o.shownTwo = true;
    if (o.lines.length < 2) {
      const l = (y) => [...Array(61).keys()].map((i) => [i / 60, y + 0.05 * Math.sin((TAU * i) / 60)]);
      o.lines = [l(0.3), l(0.72)];
      o.cutKey++;
    }
  }
  if (o.cutDone !== o.cutKey) {
    o.cutDone = o.cutKey;
    o.pieces = severed(o.lines);
  }
  o.paint.paint(o.drawn ? undefined : `cuts${o.cutKey}`, (k) => {
    k.imageSmoothingEnabled = false;
    k.drawImage(o.pieces.out, 0, 0, T, T);
    k.imageSmoothingEnabled = true;
    o.lines.forEach((l) => thread(k, l, DARK, 10));
    if (o.drawn?.length > 1) thread(k, o.drawn, BACK, 7);
  });
  const n = o.pieces.n;
  const { sq } = both(pen, b, o.paint, [[o.lines.length === 1 ? "1 cut" : `${o.lines.length || "No"} cuts`], [n === 1 ? "1 piece" : `${n} pieces`, YEL, 600, 1.4]]);
  if (!o.lines.length) under(pen, sq, "Draw a closed line");
};

// ── Seven countries, each beside each ────────────────────────────────────────────────────────
let hexes = null;
const sevenOn = (k, pick) => {
  if (!hexes) {
    hexes = { id: new Uint8Array(T * T), rim: new Float32Array(T * T) };
    for (let j = 0; j < T; j++)
      for (let i = 0; i < T; i++) {
        const [c, d] = country((i + 0.5) / T, 1 - (j + 0.5) / T);
        hexes.id[i + j * T] = c;
        hexes.rim[i + j * T] = clamp((d - 0.028) / 0.02);
      }
  }
  const img = k.createImageData(T, T);
  const col = SEVEN.map(rgb);
  const dark = rgb(DARK);
  for (let q = 0; q < T * T; q++) {
    const c = col[hexes.id[q]];
    const r = hexes.rim[q];
    for (let i = 0; i < 3; i++) img.data[4 * q + i] = mix(dark[i], c[i], r);
    img.data[4 * q + 3] = 255;
  }
  k.putImageData(img, 0, 0);
  if (pick >= 0) {
    const c = centre(pick, 0);
    const near = BESIDE.map(([i, j]) => centre(pick + i, j));
    near.forEach((e) => thread(k, even([c, e], 30), DARK, 5));
    spots(k, near, 25, INK, DARK, 4);
    spots(k, [c], 30, DARK, INK, 4);
  }
  for (let c = 0; c < 7; c++) {
    const [x, y] = at(centre(c, 0).map(wrap));
    all(k, () => label(k, String(c + 1), x, y + 11, 33, c === pick ? INK : DARK, 600));
  }
};
const seven = (pen, b) => {
  const { o } = pen;
  o.paint.paint(`seven${o.pick}`, (k) => sevenOn(k, o.pick));
  const others = [1, 2, 3, 4, 5, 6, 7].filter((i) => i !== o.pick + 1);
  const { sq } = both(pen, b, o.paint, o.pick < 0 ? [["7 countries"]] : [[`${o.pick + 1} touches`], [others.join(" "), YEL, 600, 1.2]]);
  if (o.pick < 0) under(pen, sq, "Press a country");
};

// ── Threads ──────────────────────────────────────────────────────────────────────────────────
const threads = (pen, b) => {
  const { g, o, dt, px, narrow } = pen;
  if (o.wayT < 1) {
    o.wayT = Math.min(1, o.wayT + dt / 1.6);
    const t = ease(o.wayT);
    o.way = o.wayFrom.map((p, i) => [mix(p[0], o.wayTo[i][0], t), mix(p[1], o.wayTo[i][1], t)]);
  }
  const now = o.pull?.length > 1 ? o.pull : o.way;
  o.paint.paint(undefined, (k) => {
    soil(k);
    thread(k, now, BACK, 7, INK);
    spots(k, [HOME], 16, YEL, DARK, 5);
    if (o.pull) spots(k, [now.at(-1)], 11, INK, DARK, 4);
  });
  // The plane of copies, about home.
  const s = Math.min(b.h - (narrow ? 0 : 8), b.w * 0.61);
  const f = { x: b.x + 2, y: b.y + (b.h - s) / 2, w: s, h: s };
  const cell = s / 4.4;
  const X = (x) => f.x + s / 2 + (x - 0.5) * cell;
  const Y = (y) => f.y + s / 2 - (y - 0.5) * cell;
  o.plot = f;
  o.plane = (q) => [clamp((q[0] - f.x - s / 2) / cell + 0.5, -1.65, 2.65), clamp(0.5 - (q[1] - f.y - s / 2) / cell, -1.65, 2.65)];
  g.save();
  g.beginPath();
  g.rect(f.x, f.y, s, s);
  g.clip();
  soil(o.side.g);
  for (let i = -3; i <= 3; i++)
    for (let j = -3; j <= 3; j++) {
      g.globalAlpha = (i || j ? 0.72 : 1) * clamp(g.globalAlpha + 1);
      g.drawImage(o.side.cv, X(i), Y(j + 1), cell + 0.5, cell + 0.5);
    }
  g.globalAlpha = 1;
  for (let i = -3; i <= 4; i++) {
    line(g, [[X(i), f.y], [X(i), f.y + s]], YEL, 2);
    line(g, [[f.x, Y(i)], [f.x + s, Y(i)]], SKY, 2);
  }
  const path = now.map(([x, y]) => [X(x), Y(y)]);
  line(g, path, INK, narrow ? 5 : 7);
  line(g, path, BACK, narrow ? 3 : 4);
  for (let i = -3; i <= 3; i++) for (let j = -3; j <= 3; j++) dot(g, X(HOME[0] + i), Y(HOME[1] + j), narrow ? 3.5 : 5, YEL, DARK, 1.5);
  dot(g, X(HOME[0]), Y(HOME[1]), narrow ? 6 : 9, YEL, DARK, 2.5);
  if (o.pull) dot(g, ...path.at(-1), 6, INK, DARK, 2);
  g.restore();
  const c = { x: f.x + s + (narrow ? 12 : 26), w: b.w - s - (narrow ? 14 : 28) };
  const h = c.w * 0.76;
  const y = f.y + Math.max(0, (s - h - 3 * px * 1.55) / 2);
  ring(g, o.d, o.paint, c.x, y, c.w, h, still ? 0.2 : 0.2 + 0.12 * Math.sin(o.turn * TAU));
  const [p, q] = o.pull ? ["…", "…"] : o.numbers();
  const n = (v) => String(v).replace("-", "−");
  label(g, "right, up", c.x + c.w / 2, y + h + px * 1.9, px, INK, 400, "center", c.w);
  label(g, `${n(p)}, ${n(q)}`, c.x + c.w / 2, y + h + px * 3.7, px * 1.6, YEL, 600, "center", c.w);
  say(pen, "Draw a walk from home", f.x + s / 2, f.y + s + (narrow ? 20 : 26));
};

// ── What is near ─────────────────────────────────────────────────────────────────────────────
const near = (pen, b) => {
  const { o, dt } = pen;
  const lined = o.p > 5.55 ? 1 : seg(past(o, "line"), -60, 40);
  o.shownRounds += clamp(o.rounds - o.shownRounds, 0, still ? 999 : dt * Math.max(1.5, o.rounds / 4));
  const r = 0.13;
  o.paint.paint(undefined, (k) => {
    if (lined < 1) soil(k);
    faded(k, lined, () => {
      k.fillStyle = PAPER;
      k.fillRect(0, 0, T, T);
    });
    faded(k, lined, () => {
      const wide = o.rounds > 40 ? 1.8 : 3;
      for (let i = 0; i < o.shownRounds; i++) {
        const part = Math.min(1, o.shownRounds - i);
        const y = wrap(0.21 + i * o.slope);
        for (const s of [0, -1]) line(k, [at([0, y + s]), at([part, y + s + o.slope * part])], LINE, wide);
      }
    });
    const [x, y] = at(o.spot.map(wrap));
    all(k, () => {
      k.beginPath();
      k.arc(x, y, r * T, 0, TAU);
      k.fillStyle = lined > 0.5 ? "rgba(255,206,69,.45)" : "rgba(255,206,69,.8)";
      k.fill();
      k.strokeStyle = DARK;
      k.lineWidth = 5;
      k.stroke();
      if (lined < 0.5) dot(k, x, y, 8, DARK);
    });
    if (lined > 0.5) {
      const t = o.shownRounds;
      spots(k, [[wrap(t), wrap(0.21 + t * o.slope)]], 11, YEL, DARK);
    }
  });
  const c = o.spot.map(wrap);
  // How often the line comes through the disc: each round is a straight piece.
  const slant = Math.hypot(1, o.slope);
  let strokes = 0;
  for (let i = 0; i <= Math.floor(o.shownRounds); i++)
    for (const [u, v] of [[0, -1], [0, 0], [0, 1], [0, 2], [1, -1], [1, 0], [1, 1], [1, 2], [-1, -1], [-1, 0], [-1, 1], [-1, 2]]) {
      // The part of the round that lies in this copy, and its nearest point to the middle of the disc.
      const y0 = wrap(0.21 + i * o.slope);
      const [dx, dy] = [c[0] + u, c[1] + v - y0];
      const len = Math.min(1, o.shownRounds - i);
      const t = (dx + dy * o.slope) / slant ** 2;
      if (t >= 0 && t < len && Math.hypot(dx - t, dy - t * o.slope) < r) strokes++;
    }
  const rounds = Math.floor(o.shownRounds);
  const words = lined > 0.5 ? [[o.slope === GOLD ? "α = 0.618…" : "α = ⅔"], [`${rounds} round${rounds === 1 ? "" : "s"}`], [`${strokes} stroke${strokes === 1 ? "" : "s"} in the disc`, YEL, 600]] : [["One neighbourhood", YEL, 600], ["of one point"]];
  const { sq } = both(pen, b, o.paint, words);
  under(pen, sq, "Pull the disc over a side");
};

// ── A map of the ring in the ring ────────────────────────────────────────────────────────────
const mapped = (k, A, push, x) => {
  const { points, curves } = atRest(A, push);
  k.fillStyle = PAPER;
  k.fillRect(0, 0, T, T);
  [BACK, BLUE].forEach((c, i) => {
    k.beginPath();
    curves[i].forEach(([a, b, s, t]) => {
      const [u, v] = [Math.floor(a), Math.floor(b)];
      k.moveTo(...at([a - u, b - v]));
      k.lineTo(...at([s - u, t - v]));
    });
    k.strokeStyle = c;
    k.lineWidth = 3.5;
    k.lineCap = "round";
    k.stroke();
  });
  if (x) {
    const f = image(A, push, ...x);
    const to = [x[0] + short(f[0] - x[0]), x[1] + short(f[1] - x[1])];
    thread(k, even([x, to], 40), DARK, 3);
    spots(k, [to], 11, DARK, INK, 3);
    spots(k, [x], 14, INK, DARK, 5);
  }
  spots(k, points, 12, YEL, DARK, 5);
  return points.length;
};
const maps = (pen, b, f) => {
  const { o } = pen;
  const A = MAPS[o.map];
  o.paint.paint(`map${o.map}${o.push}${o.x}`, (k) => (o.rest = mapped(k, A, o.push, o.x)));
  const m = least(A);
  const { sq } = both(pen, b, o.paint, [[o.rest === 1 ? "1 point at rest" : `${o.rest} points at rest`, YEL, 600, 1.1], [m ? `never fewer than ${m}` : "there may be none"], ["red: f(x) above or below x", INK, 400, 0.85], ["blue: f(x) beside x", INK, 400, 0.85]]);
  if (o.held !== "bar") under(pen, sq, "Pull the light dot");
  knob(pen, f, "Pull at the map", o.push, (t) => (o.push = Math.round(t * 200) / 200));
};

// ── Space full of circles ────────────────────────────────────────────────────────────────────
/** A circle of the picture: the points (z, w) with a fixed quotient, seen from one of the points as a place in space. */
export const fibre = (eta, psi, t) => {
  const [a, c] = [t + psi, t];
  const [zr, zi, wr, wi] = [Math.sin(eta) * Math.cos(a), Math.sin(eta) * Math.sin(a), Math.cos(eta) * Math.cos(c), Math.cos(eta) * Math.sin(c)];
  const k = 1 / (1.0000001 - zi);
  return [wr * k, wi * k, zr * k];
};
const shade = (t) => {
  const s = [[255, 206, 69], [255, 242, 223], [158, 216, 240], [236, 142, 98]];
  const k = wrap(t) * 4;
  const [a, b] = [s[Math.floor(k) % 4], s[(Math.floor(k) + 1) % 4]];
  return `rgb(${a.map((v, i) => Math.round(mix(v, b[i], k % 1)))})`;
};
const fibres = (pen, b, f) => {
  const { g, o, ms, px, narrow } = pen;
  const spin = o.spin + (still ? 0 : ms / 9000);
  const [cs, sn, cl, sl] = [Math.cos(spin), Math.sin(spin), Math.cos(o.lean), Math.sin(o.lean)];
  const eta = mix(0.1, Math.PI / 2 - 0.1, o.thick);
  const cx = b.x + b.w * 0.43;
  const cy = b.y + b.h / 2;
  const unit = Math.min(b.w * 0.4, b.h * 0.42) / 1.9;
  const view = ([x, y, z]) => {
    const [u, v] = [x * cs - y * sn, x * sn + y * cs];
    return [cx + u * unit, cy - (z * sl + v * cl) * unit, v * sl - z * cl];
  };
  o.plot = { x: b.x, y: b.y, w: b.w, h: b.h };
  g.save();
  g.beginPath();
  g.rect(b.x - 6, b.y, b.w + 12, b.h);
  g.clip();
  const n = narrow ? 18 : 26;
  const bits = [];
  const put = (points, colour, w) => {
    const q = points.map(view);
    for (let i = 0; i + 1 < q.length; i++) {
      if (Math.abs(q[i][0] - cx) > 2 * b.w || Math.abs(q[i][1] - cy) > 2 * b.h) continue;
      bits.push([(q[i][2] + q[i + 1][2]) / 2, q[i], q[i + 1], colour, w]);
    }
  };
  for (let i = 0; i < n; i++) {
    // Far out a circle is large, so its points are taken closer together where it is far.
    const psi = (TAU * i) / n;
    const pts = [];
    for (let j = 0; j <= 110; j++) {
      const s = (TAU * j) / 110;
      const e = Math.sin(eta);
      pts.push(fibre(eta, psi, Math.PI / 2 - psi + Math.PI + 2 * Math.atan(Math.tan((s - Math.PI) / 2) * Math.sqrt((1 + e) / (1 - e)))));
    }
    put(pts, shade(i / n), narrow ? 2.6 : 4);
  }
  // The two rings to which everything shrinks: the circle, and the straight line through its middle.
  put([...Array(97).keys()].map((j) => [Math.cos((TAU * j) / 96), Math.sin((TAU * j) / 96), 0]), DARK, narrow ? 3 : 5);
  put([...Array(81).keys()].map((j) => [0, 0, (j - 40) / 7]), DARK, narrow ? 3 : 5);
  bits.sort((p, q) => q[0] - p[0]);
  g.lineCap = "round";
  for (const [, p, q, colour, w] of bits) {
    // A dark rim shows what is in front.
    g.beginPath();
    g.moveTo(p[0], p[1]);
    g.lineTo(q[0], q[1]);
    if (colour !== DARK) {
      g.strokeStyle = BACK;
      g.lineWidth = w + 3;
      g.lineCap = "butt";
      g.stroke();
      g.lineCap = "round";
    }
    g.strokeStyle = colour;
    g.lineWidth = w;
    g.stroke();
  }
  g.restore();
  // The ball on which each circle is a point.
  const R = Math.min(b.w * 0.12, 64);
  const [bx, by] = [b.x + b.w - R - 4, b.y + R + 8];
  dot(g, bx, by, R, "#8A2015", INK, 1.5);
  const h = Math.cos(2 * eta);
  const wide = Math.sin(2 * eta);
  const dots = [...Array(n).keys()].map((i) => {
    const a = (TAU * i) / n + spin;
    return [wide * Math.cos(a), h, wide * Math.sin(a), i];
  }).sort((p, q) => p[2] - q[2]);
  dots.forEach(([x, y, z, i]) => dot(g, bx + R * x, by - R * (y * 0.92 - z * 0.39), z * 0.92 + y * 0.39 > 0 ? (narrow ? 2.6 : 4) : narrow ? 1.6 : 2.4, shade(i / n)));
  label(g, "each circle", bx, by + R + px * 1.3, px * 0.9);
  label(g, "is one point", bx, by + R + px * 2.4, px * 0.9);
  say(pen, "Drag to turn", b.x + b.w * 0.43, b.y + b.h - 6);
  knob(pen, f, "Thickness of the ring", o.thick, (t) => (o.thick = t));
};

// ── Two rings glued ──────────────────────────────────────────────────────────────────────────
const wound = (k, p, q, t) => {
  k.fillStyle = "#F3C894";
  k.fillRect(0, 0, T, T);
  for (let i = 0; i < 12; i++) {
    k.fillStyle = i % 2 ? "#F6D3A4" : "#F0BF87";
    k.fillRect((i * T) / 12, 0, T / 12, T);
  }
  thread(k, [...Array(p * 40 + 1).keys()].map((i) => [i / 40, 0.5 + (q * i) / (40 * p)]), DARK, 11);
  if (t !== undefined) spots(k, [[t, 0.5 + (q * t) / p]], 19, YEL, DARK, 5);
};
/** What q·k² leaves on division by p, for all k without a common divisor with p. */
export const squaresTimes = (q, p) => {
  const common = (a, b) => (b ? common(b, a % b) : a);
  return [...new Set([...Array(p).keys()].filter((k) => common(p, k) === 1).map((k) => (q * k * k) % p))].sort((a, b) => a - b);
};

const glued = (pen, b) => {
  const { g, o, ms, px, narrow } = pen;
  const t = still ? 0.4 : (ms / 3600) % o.along;
  o.paint.paint(undefined, (k) => wound(k, o.along, o.round, t));
  const w = Math.min(b.w * 0.7, b.h / 0.78);
  const y = b.y + (b.h - w * 0.76) / 2;
  ring(g, o.d, o.paint, b.x, y, w, w * 0.76, still ? 0 : ms / 30000);
  const c = { x: b.x + w + (narrow ? 10 : 24), w: b.w - w - (narrow ? 10 : 24) };
  const R = c.w * 0.42;
  const [cx, cy] = [c.x + c.w / 2, b.y + b.h * 0.42];
  dot(g, cx, cy, R, INK);
  const hour = (i) => (TAU * i) / o.along - Math.PI / 2;
  for (let i = 0; i < o.along; i++) {
    const a = hour(i);
    line(g, [[cx + R * 0.86 * Math.cos(a), cy + R * 0.86 * Math.sin(a)], [cx + R * Math.cos(a), cy + R * Math.sin(a)]], DARK, 3);
    label(g, String(i), cx + R * 0.68 * Math.cos(a), cy + R * 0.68 * Math.sin(a) + px * 0.4, px * (narrow ? 0.85 : 1.1), DARK, 600);
  }
  // The hours that q times a square can reach, and those that 1 and −1 stand for.
  if (o.along > 2 && past(o, "five") > -80) {
    const reached = squaresTimes(o.round, o.along);
    for (let i = 1; i < o.along; i++) {
      const at = [cx + R * 1.2 * Math.cos(hour(i)), cy + R * 1.2 * Math.sin(hour(i))];
      if (reached.includes(i)) dot(g, ...at, R * 0.085, YEL);
      if (i === 1 || i === o.along - 1) dot(g, ...at, R * 0.14, "rgba(0,0,0,0)", INK, narrow ? 1.5 : 2.5);
    }
  }
  const a = hour(t);
  line(g, [[cx, cy], [cx + R * 0.48 * Math.cos(a), cy + R * 0.48 * Math.sin(a)]], BACK, narrow ? 3 : 5);
  dot(g, cx, cy, narrow ? 3 : 5, BACK);
  label(g, `${o.along} along, ${o.round} round`, cx, cy + R + px * 1.9, px, INK, 400, "center", c.w);
  label(g, o.along === 1 ? "no thread is caught" : `after ${o.along} rounds: 0`, cx, cy + R + px * 3.4, px, YEL, 600, "center", c.w);
};

// ── A cloud ──────────────────────────────────────────────────────────────────────────────────
const joined = (k, d) => {
  k.fillStyle = PAPER;
  k.fillRect(0, 0, T, T);
  const P = CLOUD.points;
  const beside = P.map((p, i) => P.map((q, j) => (i < j && far(p, q) < d ? j : -1)).filter((j) => j >= 0));
  const from = (p, q) => [p[0] + short(q[0] - p[0]), p[1] + short(q[1] - p[1])];
  k.beginPath();
  const put = (c) => {
    const x = c.map((q) => q[0]);
    const y = c.map((q) => q[1]);
    for (const i of [-1, 0, 1])
      for (const j of [-1, 0, 1]) {
        if (Math.max(...x) + i < 0 || Math.min(...x) + i > 1 || Math.max(...y) + j < 0 || Math.min(...y) + j > 1) continue;
        c.forEach((q, n) => k[n ? "lineTo" : "moveTo"](...at([q[0] + i, q[1] + j])));
        if (c.length > 2) k.closePath();
      }
  };
  // Three points that are pairwise joined; all triangles have the same sense, so that what they cover stays covered.
  P.forEach((p, i) => beside[i].forEach((a) => beside[i].forEach((b) => {
    if (b <= a || far(P[a], P[b]) >= d) return;
    const [q, r] = [from(p, P[a]), from(p, P[b])];
    put((q[0] - p[0]) * (r[1] - p[1]) - (q[1] - p[1]) * (r[0] - p[0]) > 0 ? [p, q, r] : [p, r, q]);
  })));
  k.fillStyle = "rgba(255,190,60,.6)";
  k.fill();
  k.beginPath();
  P.forEach((p, i) => beside[i].forEach((a) => put([p, from(p, P[a])])));
  k.strokeStyle = LINE;
  k.lineWidth = d > 0.2 ? 1 : 2;
  k.stroke();
  spots(k, P, 7, DARK, "");
};
const cloud = (pen, b, f) => {
  const { g, o, px, narrow } = pen;
  const d = o.near;
  o.paint.paint(`cloud${d}`, (k) => {
    joined(k, d);
    o.clumps = clumps(CLOUD.points, d);
  });
  const { c } = both(pen, { ...b, h: b.h }, o.paint, [["", INK], ["", INK], ["", INK], ["", INK]]);
  const top = c.y + c.h + 10;
  const tall = Math.min(px * 6.2, b.y + b.h - top - px * 2.6);
  const X = (v) => c.x + (c.w * v) / 0.37;
  const list = CLOUD.bars.slice(0, narrow ? 9 : 14).sort((p, q) => p[0] - q[0]);
  list.forEach(([from, to], i) => {
    const y = top + (tall * (i + 0.5)) / list.length;
    const on = d > from && d <= to;
    line(g, [[X(from), y], [X(to), y]], to - from > 0.2 ? YEL : on ? INK : "#D98A74", narrow ? 2 : 3.5);
  });
  line(g, [[X(d), top - 4], [X(d), top + tall + 4]], INK, 1.5, [4, 4]);
  label(g, `${o.clumps} piece${o.clumps === 1 ? "" : "s"}, d = ${d.toFixed(2)}`, c.x + c.w / 2, top + tall + px * 1.7, px, INK, 400, "center", c.w);
  knob(pen, f, "Join what is nearer than d", d / 0.36, (t) => (o.near = Math.max(0.02, Math.round(t * 72) / 200)));
};

// ── Two ways ─────────────────────────────────────────────────────────────────────────────────
const crossed = (k, a, b, bend, phase) => {
  soil(k);
  k.fillStyle = "rgba(252,233,206,.55)";
  k.fillRect(0, 0, T, T);
  const A = way(a, [0.10371, 0.42193], bend, phase);
  const B = way(b, [0.57137, 0.07919], bend, -phase + 0.3);
  thread(k, B, "#2E7FB0", 9, INK);
  thread(k, A, "#F2A900", 9, DARK);
  const hit = crossings(A, B);
  spots(k, hit, 14, BACK, INK, 5);
  return hit.length;
};
const cross = (pen, b) => {
  const { o, ms } = pen;
  const [a, c] = [YELLOW[o.yellow], BLUES[o.blue]];
  const least = Math.abs(a[0] * c[1] - a[1] * c[0]);
  const t = still ? 0.2 : ms / 11000;
  const bend = o.p > 9.9 && past(o, "det") > -80 ? 0.055 * (1 - Math.cos(t * TAU)) : 0.012;
  let n = 0;
  o.paint.paint(undefined, (k) => (n = crossed(k, a, c, bend, t / 3)));
  const s = (v) => String(v).replace("-", "−");
  both(pen, b, o.paint, [[`yellow ${s(a[0])}, ${s(a[1])}`], [`blue ${s(c[0])}, ${s(c[1])}`], [n === 1 ? "1 crossing" : `${n} crossings`, YEL, 600, 1.2], [`never fewer than ${least}`]]);
};

// ── All of them ──────────────────────────────────────────────────────────────────────────────
const family = (pen, b) => {
  const { g, o } = pen;
  const S = o.small;
  S[0].paint(`f${o.jolts}`, (k) => divide(k, o.kind, o.shake[o.kind], 0));
  S[1].paint("seven", (k) => sevenOn(k, -1));
  S[2].paint("thread", (k) => {
    soil(k);
    thread(k, way([2, 3], HOME, 0.02, 0), BACK, 9, INK);
  });
  S[3].paint("map", (k) => mapped(k, MAPS.wild, 0.35));
  S[4].paint("cloud", (k) => joined(k, 0.17));
  S[5].paint("cross", (k) => crossed(k, [1, 0], [0, 1], 0.012, 0.2));
  const [cols, rows] = [2, 3];
  const w = Math.min(b.w / cols, (b.h / rows) / 0.8) * 0.94;
  S.forEach((s, i) => {
    const x = b.x + (b.w * ((i % cols) + 0.5)) / cols;
    const y = b.y + (b.h * (Math.floor(i / cols) + 0.5)) / rows;
    ring(g, o.d, s, x - w / 2, y - w * 0.38, w, w * 0.76, (i % 2 ? -1 : 1) * o.turn * 1.4 + i / 6);
  });
};
