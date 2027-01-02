// Cubes in the corner of a room, which are also lozenges in a hexagon and walks that keep apart.
import { clamp, ease, hint, mix, past, still, used } from "./engine.js";

const BACK = "#651427";
const DEEP = "#430A18";
const CREAM = "#FBEFE0";
const GOLD = "#FFC857";
const TOP = "#FBE8D0";
const LEFT = "#EF8A3C";
const RIGHT = "#2E9C95";
const INK = "#2A0710";
const FACE = "Vollkorn, serif";
/** For the figures in tables, where the low ones of the serif face would look like letters. */
const PLAIN = "Jost, sans-serif";
const COS = Math.sqrt(3) / 2;

// ── Counting ─────────────────────────────────────────────────────────────────────────────────
/** MacMahon's number of piles in a room. */
export const macmahon = (a, b, c) => {
  let [p, q] = [1n, 1n];
  for (let i = 1; i <= a; i++)
    for (let j = 1; j <= b; j++) {
      p *= BigInt(i + j + c - 1);
      q *= BigInt(i + j - 1);
    }
  return p / q;
};
export const choose = (n, k) => {
  if (k < 0 || k > n) return 0;
  let r = 1;
  for (let i = 1; i <= k; i++) r = (r * (n - k + i)) / i;
  return Math.round(r);
};
/** The determinant of a table of whole numbers, by elimination without fractions. */
export const det = (table) => {
  const m = table.map((r) => r.map(BigInt));
  let [sign, last] = [1n, 1n];
  for (let k = 0; k < m.length; k++) {
    const p = m.findIndex((r, i) => i >= k && r[k] !== 0n);
    if (p < 0) return 0n;
    if (p !== k) {
      [m[p], m[k]] = [m[k], m[p]];
      sign = -sign;
    }
    for (let i = k + 1; i < m.length; i++) for (let j = k + 1; j < m.length; j++) m[i][j] = (m[i][j] * m[k][k] - m[i][k] * m[k][j]) / last;
    last = m[k][k];
  }
  return sign * last;
};
/** How many walks lead from start i to goal j. */
export const walkTable = (a, b, c) => [...Array(c).keys()].map((i) => [...Array(c).keys()].map((j) => choose(a + b, a + i - j)));
export const signOf = (perm) => (perm.reduce((n, p, i) => n + perm.slice(i + 1).filter((q) => q < p).length, 0) % 2 ? -1 : 1);

// ── Piles ────────────────────────────────────────────────────────────────────────────────────
export const empty = (a, b, h = 0) => Array.from({ length: a }, () => Array(b).fill(h));
/** The cubes that may come or go: where, at which height, and whether the cube is there. */
export const loose = (h, c) => {
  const found = [];
  h.forEach((row, i) =>
    row.forEach((z, j) => {
      if (z < c && (!i || h[i - 1][j] > z) && (!j || row[j - 1] > z)) found.push({ i, j, z, there: false });
      if (z > 0 && !(h[i + 1]?.[j] >= z) && !(row[j + 1] >= z)) found.push({ i, j, z: z - 1, there: true });
    }),
  );
  return found;
};
/** The walk round each layer, from the left border to the right one: +1 for half a cube up, -1 for half a cube down. */
export const walksOf = (h, c) => {
  const [a, b] = [h.length, h[0].length];
  return [...Array(c).keys()].map((k) => {
    const steps = [];
    let y = b;
    for (let x = 0; x < a; x++) {
      const e = h[x].filter((z) => z > k).length;
      while (y > e) {
        steps.push(1);
        y--;
      }
      steps.push(-1);
    }
    while (y-- > 0) steps.push(1);
    return steps;
  });
};
/** A pile that is taken with the same chance as every other: Propp and Wilson's coupling from the past. */
export const anyPile = (a, b, c, rand = Math.random) => {
  const sweep = (h, u) => {
    let n = 0;
    for (let i = 0; i < a; i++)
      for (let j = 0; j < b; j++) {
        const lo = Math.max(i + 1 < a ? h[(i + 1) * b + j] : 0, j + 1 < b ? h[i * b + j + 1] : 0);
        const hi = Math.min(i ? h[(i - 1) * b + j] : c, j ? h[i * b + j - 1] : c);
        h[i * b + j] = lo + Math.floor(u[n++] * (hi - lo + 1));
      }
  };
  const past = [];
  for (let back = 8; ; back *= 2) {
    // The sweeps nearest to the present keep their chances; older ones are put before them.
    while (past.length < back) past.push(Float64Array.from({ length: a * b }, rand));
    const [low, high] = [new Int32Array(a * b), new Int32Array(a * b).fill(c)];
    for (let t = back - 1; t >= 0; t--) {
      sweep(low, past[t]);
      sweep(high, past[t]);
    }
    if (low.every((z, i) => z === high[i])) return Array.from({ length: a }, (_, i) => [...low.slice(i * b, (i + 1) * b)]);
  }
};

// ── Walks ────────────────────────────────────────────────────────────────────────────────────
/** The heights at which a walk stands after each step. */
export const heights = (start, steps) => steps.reduce((l, s) => [...l, l.at(-1) + s], [start]);
/** The first column in which two walks of a family are in one place, the lowest such place, and the two lowest starts there. */
export const meeting = (family) => {
  const l = family.map((s, i) => heights(2 * i, s));
  for (let t = 0; t < l[0].length; t++) {
    const at = l.map((q) => q[t]);
    const twice = at.filter((y, i) => at.indexOf(y) !== i);
    if (!twice.length) continue;
    const y = Math.min(...twice);
    const [i, j] = at.map((q, k) => (q === y ? k : -1)).filter((k) => k >= 0);
    return { t, y, i, j };
  }
  return null;
};
export const exchange = (family) => {
  const m = meeting(family);
  if (!m) return family;
  const f = family.map((s) => [...s]);
  f[m.i] = [...family[m.i].slice(0, m.t), ...family[m.j].slice(m.t)];
  f[m.j] = [...family[m.j].slice(0, m.t), ...family[m.i].slice(m.t)];
  return f;
};
/** To which goal each start leads. */
export const goals = (family, a, b) => family.map((s, i) => (heights(2 * i, s).at(-1) - (b - a)) / 2);
const shuffled = (l) => {
  const r = [...l];
  for (let i = r.length - 1; i > 0; i--) {
    const j = Math.floor(Math.random() * (i + 1));
    [r[i], r[j]] = [r[j], r[i]];
  }
  return r;
};
const walk = (down, up) => shuffled([...Array(down).fill(-1), ...Array(up).fill(1)]);
/** What a walk along the brink becomes if all that comes after its first fall is turned over. */
export const reflect = (steps) => {
  const t = heights(0, steps).indexOf(-1);
  return t < 0 ? steps : steps.map((s, i) => (i < t ? s : -s));
};

// ── The triangles of the hexagon ─────────────────────────────────────────────────────────────
/** The upright pieces in each column: the lowest height and how many there are. */
const column = (a, b, c, t) => {
  const low = -Math.min(t, a) + Math.max(0, t - a);
  const high = 2 * (c - 1) + Math.min(t, b) - Math.max(0, t - b);
  return Array.from({ length: (high - low) / 2 + 1 }, (_, i) => low + 2 * i);
};
/** Triangles right and left of an upright piece, and which of them are neighbours. */
export const triangles = (a, b, c) => {
  const n = a + b;
  const [rows, cols] = [[], []];
  for (let t = 0; t <= n; t++)
    for (const y of column(a, b, c, t)) {
      if (t < n) rows.push([t, y]);
      if (t > 0) cols.push([t, y]);
    }
  const table = rows.map(([t, y]) => cols.map(([s, z]) => +((s === t && z === y) || (s === t + 1 && Math.abs(z - y) === 1))));
  return { rows, cols, table };
};
/** With which triangle on the left each one on the right makes a lozenge. */
export const pairing = (h, c) => {
  const [a, b] = [h.length, h[0].length];
  const { rows, cols } = triangles(a, b, c);
  const on = new Map();
  walksOf(h, c).forEach((s, k) => heights(2 * k, s).forEach((y, t, l) => on.set(`${t},${y}`, l[t + 1])));
  const at = new Map(cols.map((q, i) => [q.join(), i]));
  return rows.map(([t, y]) => (on.has(`${t},${y}`) ? at.get(`${t + 1},${on.get(`${t},${y}`)}`) : at.get(`${t},${y}`)));
};

// ── Arrows ───────────────────────────────────────────────────────────────────────────────────
/** The corners of a hexagon with the side 2, and their neighbours. The last point is the goal. */
export const net = (() => {
  const p = [];
  for (let y = -2; y <= 2; y++) for (let x = -2; x <= 2; x++) if (Math.abs(x + y) <= 2) p.push([x + y / 2, y * COS]);
  const near = p.map((q) => p.map((r, i) => (Math.abs(Math.hypot(q[0] - r[0], q[1] - r[1]) - 1) < 1e-6 ? i : -1)).filter((i) => i >= 0));
  return { p, near, goal: p.length - 1 };
})();
export const laplace = (near, goal) => {
  const l = near.map((_, i) => i).filter((i) => i !== goal);
  return l.map((i) => l.map((j) => (i === j ? near[i].length : near[i].includes(j) ? -1 : 0)));
};
/** The circles in which the arrows lead round, each from its smallest point on, the one with the smallest point first. */
export const circles = (arrow, goal) => {
  const found = [];
  arrow.forEach((_, v) => {
    if (v === goal) return;
    const way = [v];
    while (way.at(-1) !== goal && way.length <= arrow.length) {
      const w = arrow[way.at(-1)];
      if (w === v) {
        if (Math.min(...way) === v) found.push(way);
        return;
      }
      way.push(w);
    }
  });
  return found;
};
const randomArrows = () => net.near.map((l, i) => (i === net.goal ? -1 : l[Math.floor(Math.random() * l.length)]));
/** Wilson's way to a tree: walk at random, forget the circles, and stop at what is there already. */
const randomTree = () => {
  const arrow = net.near.map(() => -1);
  const done = new Set([net.goal]);
  net.near.forEach((_, v) => {
    for (let w = v; !done.has(w); w = arrow[w]) arrow[w] = net.near[w][Math.floor(Math.random() * net.near[w].length)];
    for (let w = v; !done.has(w); w = arrow[w]) done.add(w);
  });
  return arrow;
};
const TREES = String(det(laplace(net.near, net.goal))).replace(/\B(?=(\d{3})+$)/g, " ");

const FIRST = [[2, 2, 1], [2, 1, 0], [1, 0, 0]];
const PAIR = [[1, -1, 1, 1, -1, -1], [-1, -1, 1, 1, -1, 1]];
const FAMILY = [[1, 1, -1, 1, -1, -1], [-1, 1, -1, 1, -1, 1], [1, -1, 1, -1, -1, 1]];
const BRINK = [1, -1, -1, 1, 1, 1, -1, -1];

export default {
  setup() {
    const o = this;
    Object.assign(o, {
      room: [3, 3, 3], pile: FIRST.map((r) => [...r]), small: [[2, 1], [1, 0]], spots: [], k: 0, down: null,
      pair: PAIR, brink: BRINK, family: FAMILY, moved: -1e9, arrow: null, red: new Set(), great: null, side: 20, held: {},
    });
    o.arrow = randomTree();
    // Two points beside each other, far from the goal, that send to and fro.
    o.arrow[0] = 1;
    o.arrow[1] = 0;
    const now = () => performance.now();
    const size = (room) => {
      o.room = room;
      o.pile = room[0] * room[1] * room[2] ? anyPile(...room) : [];
    };
    const more = (i) => () => size(o.room.map((n, j) => (i === j ? (n > 5 ? 1 : n + 1) : n)));
    const act = {
      fill: () => (o.pile = empty(o.room[0], o.room[1], o.room[2])),
      empty: () => (o.pile = empty(o.room[0], o.room[1])),
      stir: () => (o.pile = anyPile(...o.room)),
      grow: () => size(Array(3).fill(o.room[0] === o.room[1] && o.room[1] === o.room[2] && o.room[0] < 6 ? o.room[0] + 1 : 2)),
      deeper: more(0), wider: more(1), higher: more(2), cube: () => size([3, 3, 3]),
      another: () => (o.pair = [walk(3, 3), walk(3, 3)]) && (o.moved = -1e9),
      swap: () => (o.pair = exchange(o.pair)) && (o.moved = now()),
      step: () => (o.brink = walk(4, 4)) && (o.moved = -1e9),
      turn: () => (o.brink = reflect(o.brink)) && (o.moved = now()),
      others: () => {
        const p = shuffled([0, 1, 2]);
        o.family = p.map((g, i) => walk(3 + i - g, 3 + g - i));
        o.moved = -1e9;
      },
      exchange: () => (o.family = exchange(o.family)) && (o.moved = now()),
      arrows: () => (o.arrow = randomArrows()) && (o.red = new Set()),
      tree: () => (o.arrow = randomTree()) && (o.red = new Set()),
      colour: () => o.recolour(),
      ten: () => o.big(10), twenty: () => o.big(20), thirty: () => o.big(30), new: () => o.big(o.side),
    };
    o.el.addEventListener("click", (e) => act[e.target.closest?.("[data-do]")?.dataset.do]?.());
    const at = (e) => {
      const r = o.cv.getBoundingClientRect();
      return [e.clientX - r.left, e.clientY - r.top];
    };
    const near = (q) => o.spots.map((s) => ({ s, d: Math.hypot(q[0] - s.x, q[1] - s.y) })).filter((x) => x.d < x.s.r).sort((x, y) => x.d - y.d)[0]?.s;
    o.cv.addEventListener("pointerdown", (e) => (o.down = at(e)));
    o.cv.addEventListener("pointermove", (e) => (o.cv.style.cursor = near(at(e)) ? "pointer" : "default"));
    o.cv.addEventListener("pointerup", (e) => {
      const q = at(e);
      if (!o.down || Math.hypot(q[0] - o.down[0], q[1] - o.down[1]) > 8) return;
      const s = near(q);
      if (s) used[`cubes${o.k}`] = 1;
      s?.act();
    });
  },
  recolour() {
    const c = circles(this.arrow, net.goal)[0];
    if (!c) return;
    const r = new Set(this.red);
    if (!r.delete(c[0])) r.add(c[0]);
    this.red = r;
  },
  big(n) {
    this.side = n;
    this.great = anyPile(n, n, n);
    this.sheet = null;
  },

  draw(p) {
    const o = this;
    const g = o.cv.getContext("2d");
    const scale = o.cv.width / o.w;
    g.setTransform(scale, 0, 0, scale, 0, 0);
    g.fillStyle = BACK;
    g.fillRect(0, 0, o.w, o.h);
    o.k = clamp(Math.round(p), 0, 8);
    o.spots = [];
    const small = o.narrow;
    const pen = { g, o, small, px: small ? 15 : 20, b: o.r, t: still ? 1 : ease(clamp((performance.now() - o.moved) / 700)) };
    g.save();
    g.globalAlpha = clamp(1.6 - 2.6 * Math.abs(p - o.k));
    g.lineJoin = g.lineCap = "round";
    [room, colours, tails, brink, families, number, table, trees, great][o.k](pen);
    g.restore();
  },
};

// ── Drawing ──────────────────────────────────────────────────────────────────────────────────
const say = (n) => String(n).replace("-", "−");
const big = (n) => String(n).replace(/\B(?=(\d{3})+$)/g, " ");
const word = (g, text, x, y, px, colour = CREAM, align = "center", weight = 400, face = FACE) => {
  g.font = `${weight} ${px}px ${face}`;
  g.textAlign = align;
  g.fillStyle = colour;
  g.fillText(text, x, y);
};
/** A line that is made smaller if it is too long for the picture. */
const line = (pen, text, y, px, colour, weight) => {
  const { g, b } = pen;
  g.font = `${weight ?? 400} ${px}px ${FACE}`;
  const w = g.measureText(text).width;
  word(g, text, b.x + b.w / 2, y, w > b.w ? (px * b.w) / w : px, colour, "center", weight);
};
const foot = (pen, text, sum) => {
  const y = pen.b.y + pen.b.h;
  line(pen, text, y - pen.px * 1.5, pen.px, CREAM);
  line(pen, sum, y, pen.px * 1.3, GOLD, 600);
};
const tip = (pen, text) => hint(pen.g, `cubes${pen.o.k}`, text, pen.b.x + pen.b.w / 2, pen.b.y - pen.px * 0.1, 1, GOLD, `600 ${pen.px}px ${FACE}`);
const shape = (g, l, fill, edge, w = 1) => {
  g.beginPath();
  l.forEach((q, i) => (i ? g.lineTo(q[0], q[1]) : g.moveTo(q[0], q[1])));
  g.closePath();
  if (fill) {
    g.fillStyle = fill;
    g.fill();
  }
  if (edge) {
    g.strokeStyle = edge;
    g.lineWidth = w;
    g.stroke();
  }
};
const stroke = (g, l, colour, w) => {
  g.beginPath();
  l.forEach((q, i) => (i ? g.lineTo(q[0], q[1]) : g.moveTo(q[0], q[1])));
  g.strokeStyle = colour;
  g.lineWidth = w;
  g.stroke();
};
const disc = (g, x, y, r, fill, edge, w = 2) => {
  g.beginPath();
  g.arc(x, y, r, 0, 2 * Math.PI);
  g.fillStyle = fill;
  g.fill();
  if (!edge) return;
  g.strokeStyle = edge;
  g.lineWidth = w;
  g.stroke();
};
const rgb = (c) => [1, 3, 5].map((i) => parseInt(c.slice(i, i + 2), 16));
const blend = (c, d, t) => `rgb(${rgb(c).map((x, i) => Math.round(mix(x, rgb(d)[i], t))).join()})`;

/** Puts a room into a part of the picture, and says where a point of space lies. */
const view = (b, [a, d, c]) => {
  const s = Math.min(b.w / ((a + d) * COS), b.h / ((a + d) / 2 + c));
  const x0 = b.x + b.w / 2 + ((d - a) / 2) * COS * s;
  const y0 = b.y + b.h / 2 + ((c - (a + d) / 2) / 2) * s;
  return { s, at: (x, y, z) => [x0 + (x - y) * COS * s, y0 + ((x + y) / 2 - z) * s] };
};
/** All lozenges of a pile. `deep` is 1 if floor and walls are darker than cubes, and 0 if one cannot tell them apart. */
const lay = (g, v, h, c, deep, edge = INK, w = 1.2) => {
  const [a, b] = [h.length, h[0].length];
  const paint = (l, colour, far) => shape(g, l.map((q) => v.at(...q)), far ? blend(colour, DEEP, 0.62 * deep) : colour, edge, w);
  for (let i = 0; i < a; i++)
    for (let j = 0; j < b; j++) {
      const z = h[i][j];
      paint([[i, j, z], [i + 1, j, z], [i + 1, j + 1, z], [i, j + 1, z]], TOP, !z);
    }
  for (let k = 0; k < c; k++) {
    for (let j = 0; j < b; j++) {
      const x = h.filter((r) => r[j] > k).length;
      paint([[x, j, k], [x, j + 1, k], [x, j + 1, k + 1], [x, j, k + 1]], RIGHT, !x);
    }
    for (let i = 0; i < a; i++) {
      const y = h[i].filter((z) => z > k).length;
      paint([[i, y, k], [i + 1, y, k], [i + 1, y, k + 1], [i, y, k + 1]], LEFT, !y);
    }
  }
};
const above = (pen, lines = 2.9) => ({ x: pen.b.x, y: pen.b.y + pen.px * 0.8, w: pen.b.w, h: pen.b.h - pen.px * (lines + 0.8) });
/** The places where a cube may come or go, to be pressed. */
const places = (pen, v, h, c) => {
  const { g, o, small } = pen;
  for (const { i, j, z, there } of loose(h, c)) {
    const [x, y] = v.at(i, j, z);
    disc(g, x, y, Math.min(small ? 5 : 7, v.s * 0.17), GOLD, INK, 1.6);
    o.spots.push({ x, y, r: Math.max(16, v.s * 0.75), act: () => (h[i][j] += there ? -1 : 1) });
  }
};
const cubes = (h) => h.flat().reduce((x, y) => x + y, 0);

const room = (pen) => {
  const { g, o } = pen;
  const v = view(above(pen), o.room);
  lay(g, v, o.pile, o.room[2], 1);
  places(pen, v, o.pile, o.room[2]);
  const n = cubes(o.pile);
  foot(pen, `${n} cube${n === 1 ? "" : "s"} in a room of ${o.room.join(" × ")}`, `one of ${big(macmahon(...o.room))} piles`);
  tip(pen, "Press a yellow point");
};

const WALKS = ["#FFC857", "#FFFFFF", "#7A0F55", "#12464A", "#B3261E", "#3B2A8C"];
const colours = (pen) => {
  const { g, o, small } = pen;
  const [a, b, c] = o.room;
  const v = view(above(pen), o.room);
  const on = past(o, "walks") > 0;
  const flat = clamp(past(o, "flat") / 160);
  lay(g, v, o.pile, c, 1 - flat);
  if (on) {
    walksOf(o.pile, c).forEach((s, k) => {
      let [x, y] = [0, b];
      const l = [v.at(x, y, k + 0.5)];
      for (const q of s) {
        if (q < 0) x++;
        else y--;
        l.push(v.at(x, y, k + 0.5));
      }
      stroke(g, l, INK, small ? 6.5 : 10);
      stroke(g, l, WALKS[k], small ? 4 : 6);
      for (const q of l) disc(g, q[0], q[1], small ? 3 : 4.5, INK);
    });
  } else places(pen, v, o.pile, c);
  if (on) foot(pen, c === 1 ? `one walk, with ${a} step${a === 1 ? "" : "s"} down and ${b} up` : `${c} walks, each with ${a} step${a === 1 ? "" : "s"} down and ${b} up`, c === 1 ? "from the left to the right" : "no two of them meet");
  else foot(pen, "lozenges of the three kinds", `${a * b} light, ${b * c} green, ${a * c} orange`);
  if (!on) tip(pen, "Press a yellow point");
};

/** A field of columns in which walks go from left to right. */
const field = (pen, b, n, low, high, wide = 1.35) => {
  const pad = pen.small ? 12 : 20;
  const s = Math.min((b.w - 2 * pad) / n, ((b.h - 2 * pad) / (high - low)) * wide);
  const u = Math.min(s, (b.h - 2 * pad) / (high - low));
  const x0 = b.x + (b.w - s * n) / 2;
  const y0 = b.y + b.h / 2 + ((high + low) / 2) * u;
  return { s, u, at: (t, y) => [x0 + t * s, y0 - y * u] };
};
const track = (pen, f, l, colour, w, from = 0) => stroke(pen.g, l.slice(from).map((y, i) => f.at(i + from, y)), colour, w);
/** Several walks. Where one lies upon another, both are seen. */
const draw = (pen, f, family, colour, m, t) => {
  const { small } = pen;
  const l = family.map((s, i) => heights(2 * i, s));
  const w = (i) => (small ? [9, 5, 2.4] : [15, 8.5, 4])[i];
  l.forEach((q, i) => {
    // What has just been exchanged takes its new colour slowly.
    const other = m && (i === m.i ? m.j : i === m.j ? m.i : null);
    if (other === null || other === undefined || t >= 1) return track(pen, f, q, colour[i], w(i));
    track(pen, f, q.slice(0, m.t + 1), colour[i], w(i));
    return track(pen, f, q, blend(colour[other], colour[i], t), w(i), m.t);
  });
  l.forEach((q, i) => {
    for (const e of [0, q.length - 1]) disc(pen.g, ...f.at(e, q[e]), small ? 6 : 9, colour[i], INK);
  });
};
const dots = (pen, f, n, low, high, seen = () => true) => {
  for (let t = 0; t <= n; t++) for (let y = low; y <= high; y++) if ((y + t) % 2 === 0 && seen(t, y)) disc(pen.g, ...f.at(t, y), pen.small ? 1.3 : 2, "rgba(251,239,224,.42)");
};

const tails = (pen) => {
  const { g, o, small } = pen;
  const f = field(pen, above(pen), 6, -3, 5);
  dots(pen, f, 6, -3, 5);
  const m = meeting(o.pair);
  const crossed = goals(o.pair, 3, 3)[0] === 1;
  draw(pen, f, o.pair, [GOLD, CREAM], m, pen.t);
  if (m) {
    const [x, y] = f.at(m.t, m.y);
    disc(g, x, y, small ? 9 : 13, RIGHT, INK, 2.5);
    o.spots.push({ x, y, r: 34, act: () => Object.assign(o, { pair: exchange(o.pair), moved: performance.now() }) });
    tip(pen, "Press the place where they meet");
  }
  foot(pen, crossed ? "crossed: 15 · 15 such pairs" : m ? "wrong: they meet" : "right: they never meet, and make a pile", "20 · 20 − 15 · 15 = 175");
};

const brink = (pen) => {
  const { g, o, small } = pen;
  const f = field(pen, above(pen), 8, -7, 5);
  const [x0, y0] = f.at(0, -0.5);
  const [x1, y1] = f.at(8, -7);
  g.fillStyle = DEEP;
  g.fillRect(x0 - (small ? 8 : 16), y0, x1 - x0 + (small ? 16 : 32), y1 - y0 + (small ? 8 : 14));
  dots(pen, f, 8, -7, 5);
  g.setLineDash([7, 7]);
  stroke(g, [f.at(0, -1), f.at(8, -1)], RIGHT, 2.5);
  g.setLineDash([]);
  const l = heights(0, o.brink);
  const t = l.indexOf(-1);
  track(pen, f, l.map((y) => -2 - y), "rgba(251,239,224,.33)", small ? 3 : 5);
  if (t >= 0 && pen.t < 1) {
    track(pen, f, l.slice(0, t + 1), GOLD, small ? 5 : 8);
    track(pen, f, l.map((y) => mix(-2 - y, y, pen.t)), GOLD, small ? 5 : 8, t);
  } else track(pen, f, l, GOLD, small ? 5 : 8);
  for (const e of [0, 8]) disc(g, ...f.at(e, l[e]), small ? 6 : 9, GOLD, INK);
  if (t >= 0) {
    const [x, y] = f.at(t, -1);
    disc(g, x, y, small ? 9 : 13, RIGHT, INK, 2.5);
    o.spots.push({ x, y, r: 34, act: () => Object.assign(o, { brink: reflect(o.brink), moved: performance.now() }) });
    tip(pen, "Press the place of the first fall");
  }
  foot(pen, l[8] ? "turned over: it ends at −2, as 56 walks do" : t < 0 ? "right: it never falls" : "wrong: it falls", "70 − 56 = 14");
};

const THREE = [GOLD, CREAM, "#F2703D"];
const families = (pen) => {
  const { g, o, small, px } = pen;
  const a = above(pen);
  const f = field(pen, { ...a, h: a.h * 0.6 }, 6, -3, 7, 2.1);
  dots(pen, f, 6, -3, 7);
  const m = meeting(o.family);
  const goal = goals(o.family, 3, 3);
  draw(pen, f, o.family, THREE, m, pen.t);
  if (m) {
    const [x, y] = f.at(m.t, m.y);
    disc(g, x, y, small ? 8 : 12, RIGHT, INK, 2.5);
    o.spots.push({ x, y, r: 34, act: () => Object.assign(o, { family: exchange(o.family), moved: performance.now() }) });
    tip(pen, "Press the green point");
  }
  // The table. In each row the number of walks from this start to the goal that it has now is marked.
  const t = walkTable(3, 3, 3);
  const e = Math.min(a.h * 0.115, 54);
  const [x0, y0] = [a.x + a.w / 2 - 2 * e, a.y + a.h * 0.64];
  t.forEach((r, i) =>
    r.forEach((n, j) => {
      const [x, y] = [x0 + j * e * 1.35, y0 + i * e];
      if (goal[i] === j) {
        g.fillStyle = THREE[i];
        g.fillRect(x + 2, y + 2, e * 1.35 - 4, e - 4);
      }
      word(g, n, x + e * 0.675, y + e * 0.66, e * 0.5, goal[i] === j ? INK : CREAM, "center", 600, PLAIN);
    }),
  );
  const s = signOf(goal);
  const product = goal.map((j, i) => t[i][j]).join(" · ");
  const state = m ? `sign ${s > 0 ? "plus" : "minus"}, and the partner has the other sign` : "sign plus, and nothing to exchange";
  line(pen, state, pen.b.y + pen.b.h - px * 1.5, px, CREAM);
  line(pen, `${s > 0 ? "+" : "−"} ${product}, and all six terms make 980`, pen.b.y + pen.b.h, px * 1.15, GOLD, 600);
};

const number = (pen) => {
  const { g, o, px, small } = pen;
  const [a, b, c] = o.room;
  if (past(o, "cut") > 0) {
    // (a + d)(b + d) is ab and an angle that can be laid out straight.
    const [p, q, d] = [4, 3, 2];
    const v = above(pen);
    const s = Math.min(v.w / (p + q + d + 0.5), v.h / (q + 2 * d + 1.6));
    const [x, y] = [v.x + (v.w - s * (p + q + d)) / 2, v.y + (v.h - s * (q + 2 * d + 1.2)) / 2];
    const box = (i, j, w, h, colour, text) => {
      g.fillStyle = colour;
      g.fillRect(x + i * s, y + j * s, w * s, h * s);
      g.strokeStyle = INK;
      g.lineWidth = 2;
      g.strokeRect(x + i * s, y + j * s, w * s, h * s);
      word(g, text, x + (i + w / 2) * s, y + (j + h / 2) * s + px * 0.4, px * 1.2, INK, "center", 600);
    };
    const m = (p + q + d - (p + d)) / 2;
    box(m, 0, p, q, TOP, "ab");
    box(m + p, 0, d, q, LEFT, "db");
    box(m, q, p, d, RIGHT, "ad");
    box(m + p, q, d, d, GOLD, "dd");
    const w = q + d + 1.2;
    box(0, w, p, d, RIGHT, "ad");
    box(p, w, q, d, LEFT, "db");
    box(p + q, w, d, d, GOLD, "dd");
    foot(pen, "the strip below has the length a + b + d", "(a + d)(b + d) = ab + d(a + b + d)");
    return;
  }
  const v = view(above(pen), o.room);
  lay(g, v, o.pile, c, 0.6);
  places(pen, v, o.pile, c);
  const at = (q, text, dx, dy) => word(g, text, q[0] + dx, q[1] + dy, px * 1.05, GOLD, "center", 600);
  const off = small ? 12 : 18;
  at(v.at(a / 2, b, 0), a, -off, off + 4);
  at(v.at(a, b / 2, 0), b, off, off + 4);
  at(v.at(a, 0, c / 2), c, off, 6);
  foot(pen, `piles in a room of ${a} × ${b} × ${c}`, big(macmahon(a, b, c)));
};

const table = (pen) => {
  const { g, o, small, px } = pen;
  const a = above(pen, 3.4);
  const beside = a.w > a.h * 1.1;
  const one = beside ? { ...a, w: a.w * 0.5 } : { ...a, h: a.h * 0.52 };
  const two = beside ? { ...a, x: a.x + a.w * 0.55, w: a.w * 0.45 } : { ...a, y: a.y + a.h * 0.56, h: a.h * 0.44 };
  const { rows, cols, table: ones } = triangles(2, 2, 2);
  const mate = pairing(o.small, 2);
  const v = view(one, [2, 2, 2]);
  // An upright piece in column t at the height y lies at x - y = t - 2 on the room's own grid.
  const mid = v.at(0, 2, 0.5);
  const p = (t, y) => [mid[0] + t * COS * v.s, mid[1] - (y * v.s) / 2];
  const kind = (r) => {
    const [[t, y], [s, z]] = [rows[r], cols[mate[r]]];
    return s === t ? TOP : z > y ? RIGHT : LEFT;
  };
  const three = (t, y, side) => {
    const [x, h] = p(t, y);
    return [[x, h - v.s / 2], [x, h + v.s / 2], [x + side * COS * v.s, h]];
  };
  rows.forEach(([t, y], r) => {
    const [s, z] = cols[mate[r]];
    shape(g, three(t, y, 1), kind(r), "rgba(42,7,16,.35)", 1);
    shape(g, three(s, z, -1), blend(kind(r), INK, 0.24), "rgba(42,7,16,.35)", 1);
  });
  places(pen, v, o.small, 2);
  const n = rows.length;
  const e = Math.min(two.w, two.h) / n;
  const [x0, y0] = [two.x + (two.w - e * n) / 2, two.y + (two.h - e * n) / 2];
  g.fillStyle = DEEP;
  g.fillRect(x0 - 3, y0 - 3, e * n + 6, e * n + 6);
  ones.forEach((l, i) =>
    l.forEach((q, j) => {
      if (!q) return;
      const on = mate[i] === j;
      g.fillStyle = on ? kind(i) : "rgba(251,239,224,.2)";
      g.fillRect(x0 + j * e + 1, y0 + i * e + 1, e - 2, e - 2);
      word(g, "1", x0 + (j + 0.5) * e, y0 + (i + 0.76) * e, e * 0.72, on ? INK : "rgba(251,239,224,.75)", "center", 500, PLAIN);
    }),
  );
  const s = signOf(mate);
  foot(pen, small ? "each lozenge is a 1 in the table" : "each lozenge is a 1 in the table, in a row and a column of its own", `sign ${s > 0 ? "plus" : "minus"}, for all 20 piles`);
  tip(pen, "Press a yellow point");
  return px;
};

const trees = (pen) => {
  const { g, o, small } = pen;
  const a = above(pen);
  const s = Math.min(a.w / 4.5, a.h / (4 * COS + 0.5));
  const at = (i) => [a.x + a.w / 2 + net.p[i][0] * s, a.y + a.h / 2 + net.p[i][1] * s];
  net.near.forEach((l, i) => l.forEach((j) => j > i && stroke(g, [at(i), at(j)], "rgba(251,239,224,.2)", small ? 1.2 : 2)));
  const round = circles(o.arrow, net.goal);
  const mark = new Map(round.flatMap((c) => c.map((v) => [v, o.red.has(c[0]) ? "#FF6B4A" : "#5FD0C6"])));
  const r = small ? 6.5 : 10;
  o.arrow.forEach((w, v) => {
    if (w < 0) return;
    const [p, q] = [at(v), at(w)];
    const [dx, dy] = [(q[0] - p[0]) / s, (q[1] - p[1]) / s];
    // Two arrows along one line go beside each other.
    const side = o.arrow[w] === v ? r * 0.55 : 0;
    const [sx, sy] = [-dy * side, dx * side];
    const colour = mark.get(v) ?? GOLD;
    const [ex, ey] = [q[0] - dx * r * 1.5 + sx, q[1] - dy * r * 1.5 + sy];
    stroke(g, [[p[0] + sx, p[1] + sy], [ex - dx * r * 0.8, ey - dy * r * 0.8]], colour, small ? 3 : 5);
    shape(g, [[ex, ey], [ex - dx * r * 1.4 - dy * r * 0.75, ey - dy * r * 1.4 + dx * r * 0.75], [ex - dx * r * 1.4 + dy * r * 0.75, ey - dy * r * 1.4 - dx * r * 0.75]], colour);
  });
  net.near.forEach((l, i) => {
    const [x, y] = at(i);
    if (i === net.goal) return disc(g, x, y, r * 1.5, GOLD, CREAM, 3);
    disc(g, x, y, r * 0.8, CREAM, INK);
    return o.spots.push({ x, y, r: s * 0.45, act: () => {
      o.arrow = o.arrow.map((w, v) => (v === i ? l[(l.indexOf(w) + 1) % l.length] : w));
      const left = new Set(circles(o.arrow, net.goal).map((c) => c[0]));
      o.red = new Set([...o.red].filter((v) => left.has(v)));
    } });
  });
  const reds = round.filter((c) => o.red.has(c[0])).length;
  const n = round.length;
  foot(pen, n ? `${n} circle${n === 1 ? "" : "s"}, ${reds || "none"} of them red: counts ${reds % 2 ? "−1" : "+1"}` : "no circle: a tree, and it counts +1", `${TREES} trees in all`);
  tip(pen, "Press a point to turn its arrow");
};

const great = (pen) => {
  const { g, o, small } = pen;
  if (!o.great) o.big(20);
  const n = o.side;
  const a = above(pen, 3.1);
  const v = view(a, [n, n, n]);
  const key = [Math.round(a.x), Math.round(a.w), Math.round(a.h), o.d].join();
  // Thousands of lozenges are drawn once and kept.
  if (!o.sheet || o.sheet.key !== key) {
    const c = document.createElement("canvas");
    c.width = o.cv.width;
    c.height = o.cv.height;
    const q = c.getContext("2d");
    q.scale(o.d, o.d);
    q.lineJoin = "round";
    lay(q, v, o.great, n, 0, "rgba(42,7,16,.45)", n > 20 ? 0.4 : 0.8);
    o.sheet = { c, key };
  }
  g.drawImage(o.sheet.c, 0, 0, o.w, o.h);
  if (past(o, "circle") > 0) {
    const [x, y] = v.at(0, 0, 0);
    g.beginPath();
    g.arc(x, y, n * COS * v.s, 0, 2 * Math.PI);
    g.lineWidth = small ? 5 : 8;
    g.strokeStyle = CREAM;
    g.stroke();
    g.lineWidth = small ? 2.5 : 4;
    g.strokeStyle = INK;
    g.stroke();
  } else if (past(o, "corner") > 0) {
    const [x, y] = v.at(0, 0, n);
    disc(g, x, y + v.s * 0.5, small ? 5 : 8, BACK, CREAM, 2.5);
  }
  const digits = String(macmahon(n, n, n)).length;
  foot(pen, `any pile in a room of ${n} × ${n} × ${n}`, `the number of piles has ${digits} digits`);
};
