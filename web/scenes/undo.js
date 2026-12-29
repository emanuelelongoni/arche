// A board on which one paints, and steps that cannot be undone: what is the best answer from either side?
import { clamp, ease, hint, mix, past, still, used } from "./engine.js";

const BACK = "#43B8AD";
const INK = "#0C1C20";
const PAPER = "#F7F2E4";
const WINE = "#8E1B3F";
const BLUE = "#1F4E8C";
const GOLD = "#FFD45E";
const LINE = "rgba(12,28,32,.3)";
const FACE = "Bricolage, sans-serif";
const [NX, NY] = [8, 6];

// ── The board: a figure says of each column which of its cells are painted ───────────────────
export const some = (fig) => fig.map((c) => c.some(Boolean));
export const every = (fig) => fig.map((c) => c.every(Boolean));
export const either = (a, b) => a.map((c, x) => c.map((q, y) => q || b[x][y]));
export const common = (a, b) => a.map((c, x) => c.map((q, y) => q && b[x][y]));
/** A figure from its rows, from top to bottom. */
const figure = (...rows) => Array.from({ length: rows[0].length }, (_, x) => rows.map((r) => r[x] === "#"));
const HOUSE = figure("...#....", "..###..#", ".#####.#", ".#.#.#.#", ".###.#.#", ".###.#.#");
const TWO = [
  figure(".####...", ".#..#...", ".####...", ".#......", ".#......", ".#......"),
  figure(".#..#...", ".##.#.##", ".#......", ".#..##.#", ".#..#..#", ".#..##.."),
];

// ── A table of kinds and what they have ──────────────────────────────────────────────────────
export const HAS = ["lays eggs", "can fly", "has feathers", "gives milk", "has a backbone", "has four legs"];
export const KINDS = [
  ["duck", "###.#."], ["bee", "##...."], ["bat", ".#.##."], ["penguin", "#.#.#."],
  ["platypus", "#..###"], ["frog", "#...##"], ["cat", "...###"], ["salmon", "#...#."],
].map(([name, r]) => ({ name, has: [...r].map((q) => q === "#") }));
/** What all the chosen kinds have. */
export const shared = (rows) => HAS.map((_, j) => rows.every((on, i) => !on || KINDS[i].has[j]));
/** The kinds that have everything that is asked for. */
export const holders = (cols) => KINDS.map((k) => cols.every((on, j) => !on || k.has[j]));

// ── Pins and a rubber band ───────────────────────────────────────────────────────────────────
/** The corners of the smallest polygon round some points. */
export const band = (points) => {
  const p = [...points].sort((a, b) => a[0] - b[0] || a[1] - b[1]);
  if (p.length < 3) return p;
  const half = (l) => {
    const h = [];
    for (const q of l) {
      while (h.length > 1) {
        const [a, b] = h.slice(-2);
        if ((b[0] - a[0]) * (q[1] - a[1]) - (b[1] - a[1]) * (q[0] - a[0]) > 0) break;
        h.pop();
      }
      h.push(q);
    }
    return h.slice(0, -1);
  };
  return [...half(p), ...half(p.reverse())];
};

// ── Words ────────────────────────────────────────────────────────────────────────────────────
/** Where a drawing pen stands after each letter: f is a step ahead, l and r are quarter turns. */
export const drive = (text) => {
  const way = [{ x: 0, y: 0, a: 0 }];
  for (const s of text) {
    const { x, y, a } = way.at(-1);
    const d = [[1, 0], [0, 1], [-1, 0], [0, -1]][a];
    way.push(s === "f" ? { x: x + d[0], y: y + d[1], a } : { x, y, a: (a + (s === "l" ? 1 : 3)) % 4 });
  }
  return way;
};
export const VALUES = {
  sum: { name: "the sum", of: (l) => l.reduce((a, b) => a + b, 0) },
  top: { name: "the largest", of: (l) => Math.max(0, ...l) },
  mean: { name: "the mean", of: (l) => l.reduce((a, b) => a + b, 0) / l.length },
};
const WORDS = [[[2, 4], [9], [1, 5, 3]], [[6, 2, 1], [3, 5]], [[8], [1, 1], [2, 0, 4]], [[5, 1], [7, 7, 1], [3]]];
/** A number of the page as it is, and not rounded: a whole number or a fraction. */
export const fraction = (x) => {
  for (let d = 1; d <= 60; d++) if (Math.abs(x * d - Math.round(x * d)) < 1e-9) return d === 1 ? String(Math.round(x)) : `${Math.round(x * d)}/${d}`;
  return `≈ ${x.toFixed(2)}`;
};
const INKS = [PAPER, GOLD, WINE];

export default {
  setup() {
    const o = this;
    Object.assign(o, {
      fig: HOUSE.map((c) => [...c]), two: TWO.map((f) => f.map((c) => [...c])), brush: 0, join: "either", x: 3.6, show: null,
      rows: KINDS.map((k) => k.name === "duck" || k.name === "frog"), pins: [[1, 2], [3, 5], [6, 4.4], [5, 1], [3.4, 3]],
      text: "fflfflfrff", nested: 0, value: "sum", cells: Array.from({ length: 5 }, (_, x) => Array.from({ length: 4 }, (_, y) => (x * 2 + y * y + (x > 2 ? 1 : 0)) % 3)),
      split: 3, spots: [], k: 0, hold: null, moved: -1e9,
    });
    const act = {
      house: () => (o.fig = HOUSE.map((c) => [...c])),
      any: () => {
        const n = Array.from({ length: NX }, () => Math.random());
        o.fig = n.map((q) => Array.from({ length: NY }, () => Math.random() < (q < 0.25 ? 0 : q > 0.7 ? 1.1 : 0.45)));
      },
      over: () => (o.show = o.show === "over" ? null : "over"),
      under: () => (o.show = o.show === "under" ? null : "under"),
      either: () => (o.join = "either"), common: () => (o.join = "common"),
      first: () => (o.brush = 0), second: () => (o.brush = 1),
      none: () => (o.rows = KINDS.map(() => false)), all: () => (o.rows = KINDS.map(() => true)),
      back: () => (o.rows = holders(shared(o.rows))),
      pins: () => (o.pins = Array.from({ length: 7 }, () => [0.6 + 6.8 * Math.random(), 0.6 + 4.8 * Math.random()])),
      square: () => (o.text = "flflflfl"), stairs: () => (o.text = "flfrflfrflfr"), clear: () => (o.text = ""),
      sum: () => (o.value = "sum"), top: () => (o.value = "top"), mean: () => (o.value = "mean"),
      words: () => (o.nested = (o.nested + 1) % WORDS.length),
      paint: () => (o.cells = o.cells.map((c) => c.map(() => Math.floor(Math.random() * 3)))),
    };
    o.el.addEventListener("click", (e) => act[e.target.closest?.("[data-do]")?.dataset.do]?.());
    const at = (e) => {
      const r = o.cv.getBoundingClientRect();
      return [e.clientX - r.left, e.clientY - r.top];
    };
    const inside = (q) => o.spots.find((s) => q[0] >= s.x && q[0] <= s.x + s.w && q[1] >= s.y && q[1] <= s.y + s.h);
    o.cv.addEventListener("pointerdown", (e) => {
      const q = at(e);
      const s = inside(q);
      o.hold = { q, s, last: null };
      if (s?.drag) {
        o.hold.mode = s.begin?.(q);
        s.drag(q, o.hold.mode);
        o.cv.setPointerCapture(e.pointerId);
        used[`undo${o.k}`] = 1;
        e.preventDefault();
      }
    });
    o.cv.addEventListener("pointermove", (e) => {
      const q = at(e);
      if (o.hold?.s?.drag) return inside(q)?.drag?.(q, o.hold.mode);
      o.cv.style.cursor = inside(q) ? "pointer" : "default";
      return undefined;
    });
    o.cv.addEventListener("pointerup", (e) => {
      const q = at(e);
      const h = o.hold;
      o.hold = null;
      if (!h || h.s?.drag || Math.hypot(q[0] - h.q[0], q[1] - h.q[1]) > 8) return;
      const s = inside(q);
      if (s) used[`undo${o.k}`] = 1;
      s?.act?.(q);
    });
    o.cv.addEventListener("pointercancel", () => (o.hold = null));
    o.cv.addEventListener("touchstart", (e) => {
      if (o.hold?.s?.drag) e.preventDefault();
    }, { passive: false });
  },

  draw(p) {
    const o = this;
    const g = o.cv.getContext("2d");
    const scale = o.cv.width / o.w;
    g.setTransform(scale, 0, 0, scale, 0, 0);
    g.fillStyle = BACK;
    g.fillRect(0, 0, o.w, o.h);
    o.k = clamp(Math.round(p), 0, 7);
    o.spots = [];
    const small = o.narrow;
    const pen = { g, o, small, px: small ? 14 : 19, b: o.r };
    g.save();
    g.globalAlpha = clamp(1.6 - 2.6 * Math.abs(p - o.k));
    g.lineJoin = g.lineCap = "round";
    [opening, sentence, table, rubber, letters, brackets, hands, cut][o.k](pen);
    g.restore();
  },
};

// ── Drawing ──────────────────────────────────────────────────────────────────────────────────
/** For single figures: the low ones of the other face are hard to compare. */
const PLAIN = "Jost, sans-serif";
const word = (g, text, x, y, px, colour = INK, align = "center", weight = 400) => {
  g.font = `${weight} ${px}px ${/^[\d.]+$/.test(text) ? PLAIN : FACE}`;
  g.textAlign = align;
  g.fillStyle = colour;
  g.fillText(text, x, y);
};
const line = (pen, text, y, px, weight) => {
  const { g, b } = pen;
  g.font = `${weight} ${px}px ${FACE}`;
  const w = g.measureText(text).width;
  word(g, text, b.x + b.w / 2, y, w > b.w ? (px * b.w) / w : px, INK, "center", weight);
};
const foot = (pen, text, sum) => {
  const y = pen.b.y + pen.b.h;
  line(pen, text, y - pen.px * 1.55, pen.px, 400);
  line(pen, sum, y, pen.px * 1.25, 600);
};
const tip = (pen, text) => hint(pen.g, `undo${pen.o.k}`, text, pen.b.x + pen.b.w / 2, pen.b.y - pen.px * 0.1, 1, INK, `600 ${pen.px}px ${FACE}`);
const above = (pen, lines = 2.9) => ({ x: pen.b.x, y: pen.b.y + pen.px * 0.8, w: pen.b.w, h: pen.b.h - pen.px * (lines + 0.8) });
const rect = (g, x, y, w, h, fill, edge, width = 1) => {
  if (fill) {
    g.fillStyle = fill;
    g.fillRect(x, y, w, h);
  }
  if (!edge) return;
  g.strokeStyle = edge;
  g.lineWidth = width;
  g.strokeRect(x, y, w, h);
};
const stroke = (g, l, colour, w, close = false) => {
  g.beginPath();
  l.forEach((q, i) => (i ? g.lineTo(q[0], q[1]) : g.moveTo(q[0], q[1])));
  if (close) g.closePath();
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
/** A row of lamps under the columns, with its name at the left. */
const lamps = (pen, x0, y, s, on, name, colour, sign = "") => {
  const { g, px } = pen;
  const h = Math.min(s * 0.62, px * 1.35);
  on.forEach((q, x) => rect(g, x0 + x * s + 2, y, s - 4, h, q ? colour : "rgba(247,242,228,.28)", INK, q ? 1.6 : 0.8));
  word(g, name, x0 - px * 0.5, y + h * 0.5 + px * 0.33, px * 0.92, INK, "right", 600);
  if (sign) word(g, sign, x0 + on.length * s + px * 0.35, y + h * 0.5 + px * 0.33, px * 1.05, INK, "left", 600);
  return h;
};

/** The painted board with its two rows of lamps. */
const shades = (pen) => {
  const { g, o, px } = pen;
  const a = above(pen);
  const label = px * 3.3;
  const s = Math.min((a.w - label) / NX, (a.h - px * 4.4) / NY);
  const x0 = a.x + label + (a.w - label - s * NX) / 2;
  const y0 = a.y + (a.h - s * NY - px * 4.4) / 2;
  const [lo, hi] = [some(o.fig), every(o.fig)];
  o.fig.forEach((c, x) => {
    const mark = o.show === "over" ? lo[x] : o.show === "under" ? hi[x] : false;
    c.forEach((q, y) => rect(g, x0 + x * s, y0 + y * s, s, s, q ? (mark && o.show === "under" ? WINE : o.show === "under" ? "#B9768B" : WINE) : mark ? GOLD : PAPER, LINE));
    if (mark) rect(g, x0 + x * s, y0, s, s * NY, null, INK, 3);
  });
  rect(g, x0, y0, s * NX, s * NY, null, INK, 2);
  const h = lamps(pen, x0, y0 + s * NY + px * 0.7, s, lo, "some", GOLD);
  lamps(pen, x0, y0 + s * NY + px * 1.5 + h, s, hi, "every", WINE);
  const cell = (q) => [clamp(Math.floor((q[0] - x0) / s), 0, NX - 1), clamp(Math.floor((q[1] - y0) / s), 0, NY - 1)];
  o.spots.push({
    x: x0, y: y0, w: s * NX, h: s * NY,
    begin: (q) => {
      const [x, y] = cell(q);
      return !o.fig[x][y];
    },
    drag: (q, mode) => {
      const [x, y] = cell(q);
      o.fig[x][y] = mode;
    },
  });
  const n = (l) => l.filter(Boolean).length;
  foot(pen, `some cell is painted in ${n(lo)} column${n(lo) === 1 ? "" : "s"}, every cell in ${n(hi)}`, o.show === "over" ? "the fewest full columns that cover it" : o.show === "under" ? "the most full columns that fit into it" : "two answers");
};
const opening = (pen) => {
  shades(pen);
  tip(pen, "Paint on the board");
};

const RULER = 8;
const ruler = (pen) => {
  const { g, o, px, small } = pen;
  const a = above(pen);
  const s = (a.w - 40) / RULER;
  const at = (x) => a.x + 20 + x * s;
  const y = a.y + a.h * 0.5;
  const [f, c] = [Math.floor(o.x), Math.ceil(o.x)];
  rect(g, at(0), y - 9, f * s, 18, WINE);
  rect(g, at(c), y - 9, (RULER - c) * s, 18, GOLD);
  stroke(g, [[at(0), y], [at(RULER), y]], INK, 2.5);
  for (let n = 0; n <= RULER; n++) {
    disc(g, at(n), y, small ? 6 : 9, n === f || n === c ? INK : PAPER, INK);
    word(g, n, at(n), y + px * 2, px, INK, "center", n === f || n === c ? 600 : 400);
  }
  stroke(g, [[at(o.x), y - a.h * 0.2], [at(o.x), y]], INK, 3);
  disc(g, at(o.x), y - a.h * 0.2, small ? 11 : 15, PAPER, INK, 3);
  word(g, `x = ${o.x.toFixed(1)}`, at(o.x), y - a.h * 0.2 - px * 1.4, px * 1.1, INK, "center", 600);
  o.spots.push({ x: a.x, y: y - a.h * 0.42, w: a.w, h: a.h * 0.7, drag: (q) => (o.x = Math.round(clamp((q[0] - a.x - 20) / s, 0, RULER) * 10) / 10) });
  hint(g, "undoruler", "Pull the number", a.x + a.w / 2, pen.b.y - px * 0.1, o.x === 3.6 ? 1 : 0, INK, `600 ${px}px ${FACE}`);
  foot(pen, "from above: the least whole number that is not below x", `rounded up ${c}, rounded down ${f}`);
};
const sentence = (pen) => {
  const { g, o, px } = pen;
  if (past(o, "ruler") > 0) return ruler(pen);
  const a = above(pen);
  const label = px * 5.6;
  const right = px * 1.5;
  const s = Math.min((a.w - label - right) / NX, (a.h - px * 7.6) / NY);
  const x0 = a.x + label + (a.w - label - right - s * NX) / 2;
  const y0 = a.y + (a.h - s * NY - px * 7.6) / 2;
  const [f, h] = o.two;
  const join = o.join === "either" ? either : common;
  const both = join(f, h);
  f.forEach((c, x) => c.forEach((_, y) => {
    const [p, q] = [f[x][y], h[x][y]];
    const [cx, cy] = [x0 + x * s, y0 + y * s];
    rect(g, cx, cy, s, s, PAPER, LINE);
    if (p) rect(g, cx, cy, q ? s / 2 : s, s, WINE);
    if (q) rect(g, cx + (p ? s / 2 : 0), cy, p ? s / 2 : s, s, BLUE);
    if (both[x][y]) rect(g, cx + 2, cy + 2, s - 4, s - 4, null, GOLD, Math.max(2, s * 0.07));
  }));
  rect(g, x0, y0, s * NX, s * NY, null, INK, 2);
  const pair = (m) => m(f).map((p, x) => (o.join === "either" ? p || m(h)[x] : p && m(h)[x]));
  const same = (p, q) => (p.join() === q.join() ? "=" : "≠");
  const way = o.join === "either" ? "or" : "and";
  let y = y0 + s * NY + px * 0.6;
  for (const [m, name, colour] of [[some, "some", GOLD], [every, "every", INK]]) {
    const [p, q] = [m(both), pair(m)];
    y += lamps(pen, x0, y, s, p, `${name} (${way})`, colour) + px * 0.25;
    y += lamps(pen, x0, y, s, q, `${name} ${way} ${name}`, colour, same(p, q)) + px * 0.65;
  }
  const cell = (q) => [clamp(Math.floor((q[0] - x0) / s), 0, NX - 1), clamp(Math.floor((q[1] - y0) / s), 0, NY - 1)];
  o.spots.push({
    x: x0, y: y0, w: s * NX, h: s * NY,
    begin: (q) => {
      const [x, z] = cell(q);
      return !o.two[o.brush][x][z];
    },
    drag: (q, mode) => {
      const [x, z] = cell(q);
      o.two[o.brush][x][z] = mode;
    },
  });
  foot(pen, o.join === "either" ? "golden frame: painted in red or in blue" : "golden frame: painted in red and in blue", o.join === "either" ? "“some” may be taken apart at “or”" : "“every” may be taken apart at “and”");
  return tip(pen, `Paint in ${o.brush ? "blue" : "red"}`);
};

const table = (pen) => {
  const { g, o, px } = pen;
  const a = above(pen);
  const label = px * 5;
  const head = px * 5.6;
  const s = Math.min((a.w - label - px * 3) / HAS.length, 70);
  const h = Math.min((a.h - head) / KINDS.length, px * 2.3);
  const x0 = a.x + label + (a.w - label - px * 3 - s * HAS.length) / 2;
  const y0 = a.y + head + (a.h - head - h * KINDS.length) / 2;
  const cols = shared(o.rows);
  const back = holders(cols);
  HAS.forEach((t, j) => {
    g.save();
    g.translate(x0 + (j + 0.5) * s, y0 - px * 0.5);
    g.rotate(-0.82);
    word(g, t, 0, 0, px * 0.95, INK, "left", cols[j] ? 600 : 400);
    g.restore();
  });
  KINDS.forEach((k, i) => {
    const y = y0 + i * h;
    if (o.rows[i]) rect(g, x0 - label, y, label, h, GOLD);
    k.has.forEach((q, j) => {
      const lit = back[i] && cols[j];
      rect(g, x0 + j * s, y, s, h, lit ? WINE : o.rows[i] ? GOLD : PAPER, LINE);
      if (q) disc(g, x0 + (j + 0.5) * s, y + h / 2, Math.min(s, h) * 0.2, lit ? PAPER : INK);
    });
    word(g, k.name, x0 - px * 0.5, y + h / 2 + px * 0.35, px, INK, "right", o.rows[i] ? 600 : 400);
    if (back[i] && !o.rows[i]) word(g, "too", x0 + s * HAS.length + px * 0.4, y + h / 2 + px * 0.35, px, INK, "left", 600);
    o.spots.push({ x: x0 - label, y, w: label + s * HAS.length, h, act: () => (o.rows = o.rows.map((q, r) => (r === i ? !q : q))) });
  });
  rect(g, x0, y0, s * HAS.length, h * KINDS.length, null, INK, 2);
  const names = HAS.filter((_, j) => cols[j]);
  const n = back.filter(Boolean).length;
  foot(pen, names.length === HAS.length ? "common to all chosen: everything" : names.length ? `common to all chosen: ${names.join(", ")}` : "common to all chosen: nothing here", `${n || "none"} of the ${KINDS.length} ${n === 1 ? "has" : "have"} all of it`);
  tip(pen, "Press the name of an animal");
};

const rubber = (pen) => {
  const { g, o, px, small } = pen;
  const a = above(pen);
  const s = Math.min(a.w / NX, a.h / NY);
  const [x0, y0] = [a.x + (a.w - s * NX) / 2, a.y + (a.h - s * NY) / 2];
  const at = ([x, y]) => [x0 + x * s, y0 + y * s];
  for (let x = 0; x < NX; x++) for (let y = 0; y < NY; y++) rect(g, x0 + x * s, y0 + y * s, s, s, PAPER, LINE);
  rect(g, x0, y0, s * NX, s * NY, null, INK, 2);
  if (past(o, "inner") > 0) {
    // Two parts of an angle that are as large as they can be without a dent. Both are drawn at their full size:
    // where their sides fall together, the blue line lies on the wider red one.
    const bend = [[1, 0.5], [3, 0.5], [3, 3.5], [7, 3.5], [7, 5.5], [1, 5.5]].map(at);
    g.beginPath();
    bend.forEach((q, i) => (i ? g.lineTo(...q) : g.moveTo(...q)));
    g.closePath();
    g.fillStyle = "#E39AAE";
    g.fill();
    stroke(g, bend, INK, 2, true);
    stroke(g, [[1, 0.5], [3, 0.5], [3, 5.5], [1, 5.5]].map(at), WINE, small ? 9 : 13, true);
    stroke(g, [[1, 3.5], [7, 3.5], [7, 5.5], [1, 5.5]].map(at), BLUE, small ? 4 : 6, true);
    g.setLineDash([7, 7]);
    stroke(g, [at([2.5, 1.2]), at([6.3, 4.2])], INK, 2.5);
    g.setLineDash([]);
    for (const q of [[2.5, 1.2], [6.3, 4.2]]) disc(g, ...at(q), small ? 5 : 8, GOLD, INK);
    foot(pen, "red and blue have no dent, and neither can grow", "together they have one");
    return;
  }
  const hull = band(o.pins).map(at);
  if (hull.length > 2) {
    // The lines along the sides of the band.
    g.save();
    g.beginPath();
    g.rect(x0, y0, s * NX, s * NY);
    g.clip();
    hull.forEach((p, i) => {
      const q = hull[(i + 1) % hull.length];
      const l = Math.hypot(q[0] - p[0], q[1] - p[1]) || 1;
      const [dx, dy] = [((q[0] - p[0]) / l) * 2000, ((q[1] - p[1]) / l) * 2000];
      stroke(g, [[p[0] - dx, p[1] - dy], [p[0] + dx, p[1] + dy]], "rgba(31,78,140,.45)", 1.5);
    });
    g.restore();
    g.beginPath();
    hull.forEach((q, i) => (i ? g.lineTo(...q) : g.moveTo(...q)));
    g.closePath();
    g.fillStyle = "rgba(255,212,94,.75)";
    g.fill();
  }
  if (hull.length > 1) stroke(g, hull, WINE, small ? 4 : 6, true);
  for (const q of o.pins) disc(g, ...at(q), small ? 6 : 9, INK, PAPER);
  o.spots.push({ x: x0, y: y0, w: s * NX, h: s * NY, act: (q) => {
    const p = [(q[0] - x0) / s, (q[1] - y0) / s];
    const near = o.pins.findIndex((r) => Math.hypot(r[0] - p[0], r[1] - p[1]) * s < 24);
    o.pins = near >= 0 ? o.pins.filter((_, i) => i !== near) : [...o.pins, p];
  } });
  const n = o.pins.length;
  foot(pen, `${n || "no"} pin${n === 1 ? "" : "s"}, and what lies in all half-planes round them`, n > 2 ? "the smallest figure without a dent that holds them" : "three pins that are not in line make it wide");
  tip(pen, "Press to put a pin, or to take one away");
  return px;
};

const letters = (pen) => {
  const { g, o, px, small } = pen;
  const a = above(pen);
  const key = Math.min(a.w / 7, px * 3);
  const c = { x: a.x, y: a.y, w: a.w, h: a.h - key - px * 3.2 };
  const way = drive(o.text);
  const [xs, ys] = [way.map((q) => q.x), way.map((q) => q.y)];
  const [l, r, b, t] = [Math.min(-1, ...xs), Math.max(3, ...xs), Math.min(-1, ...ys), Math.max(3, ...ys)];
  const s = Math.min(c.w / (r - l + 1), c.h / (t - b + 1));
  const at = (x, y) => [c.x + c.w / 2 + (x - (l + r) / 2) * s, c.y + c.h / 2 - (y - (b + t) / 2) * s];
  for (let x = l; x <= r; x++) for (let y = b; y <= t; y++) disc(g, ...at(x, y), small ? 1.6 : 2.4, "rgba(12,28,32,.35)");
  stroke(g, way.map((q) => at(q.x, q.y)), WINE, small ? 5 : 8);
  disc(g, ...at(0, 0), small ? 6 : 9, PAPER, INK, 2.5);
  const e = way.at(-1);
  g.save();
  g.translate(...at(e.x, e.y));
  g.rotate((-e.a * Math.PI) / 2);
  const u = small ? 11 : 16;
  g.beginPath();
  g.moveTo(u, 0);
  g.lineTo(-u * 0.7, u * 0.75);
  g.lineTo(-u * 0.7, -u * 0.75);
  g.closePath();
  g.fillStyle = GOLD;
  g.fill();
  g.strokeStyle = INK;
  g.lineWidth = 2.5;
  g.stroke();
  g.restore();
  // The word, and the three letters to press.
  const y = c.y + c.h + px * 1.9;
  // Written apart, so that two letters f do not grow together.
  g.letterSpacing = "1.5px";
  const shown = o.text.length > 26 ? `…${o.text.slice(-25)}` : o.text;
  g.font = `600 ${px * 1.5}px ${FACE}`;
  const w = g.measureText(shown).width;
  word(g, shown || "the empty word", a.x + a.w / 2, y, px * 1.5 * Math.min(1, a.w / (w || 1)), INK, "center", shown ? 600 : 400);
  g.letterSpacing = "0px";
  ["f", "l", "r", "⌫"].forEach((q, i) => {
    const x = a.x + a.w / 2 + (i - 2) * key * 1.2 + key * 0.1;
    rect(g, x, y + px * 0.8, key, key * 0.9, PAPER, INK, 2);
    word(g, q, x + key / 2, y + px * 0.8 + key * 0.6, px * 1.2, INK, "center", 600);
    o.spots.push({ x, y: y + px * 0.8, w: key, h: key * 0.9, act: () => (o.text = i === 3 ? o.text.slice(0, -1) : o.text.length < 60 ? o.text + q : o.text) });
  });
  const home = !e.x && !e.y && !e.a;
  foot(pen, "f: a step ahead, l: a quarter turn left, r: right", home ? "in all: nothing has moved" : `${o.text.length} letter${o.text.length === 1 ? "" : "s"}, one motion`);
  tip(pen, "Press a letter");
};

const brackets = (pen) => {
  const { g, o, px, small } = pen;
  const a = above(pen);
  const nested = WORDS[o.nested];
  const v = VALUES[o.value];
  const show = fraction;
  const u = Math.min(a.w / 11, px * 2.4);
  const row = (l, cx, y, colour) => {
    const x0 = cx - (l.length * u) / 2;
    rect(g, x0 - 5, y - u / 2 - 5, l.length * u + 10, u + 10, colour, INK, 2);
    l.forEach((q, i) => {
      rect(g, x0 + i * u + 3, y - u / 2 + 3, u - 6, u - 6, PAPER, LINE);
      word(g, show(q), x0 + (i + 0.5) * u, y + px * 0.36, px * (show(q).length > 3 ? 0.8 : 1.05), INK, "center", 600);
    });
  };
  const arrow = (p, q, text, side) => {
    const l = Math.hypot(q[0] - p[0], q[1] - p[1]);
    const [dx, dy] = [(q[0] - p[0]) / l, (q[1] - p[1]) / l];
    stroke(g, [p, q], INK, 2.5);
    stroke(g, [[q[0] - dx * 10 - dy * 7, q[1] - dy * 10 + dx * 7], q, [q[0] - dx * 10 + dy * 7, q[1] - dy * 10 - dx * 7]], INK, 2.5);
    word(g, text, (p[0] + q[0]) / 2 + side * px * 0.9, (p[1] + q[1]) / 2 + px * 0.2, px * 0.92, INK, side < 0 ? "right" : "left");
  };
  const flat = nested.flat();
  const inner = nested.map(v.of);
  const [m, y1, y2, y3] = [a.x + a.w / 2, a.y + a.h * 0.13, a.y + a.h * 0.52, a.y + a.h * 0.9];
  const gap = u * 0.45;
  const wide = flat.length * u + (nested.length - 1) * gap;
  rect(g, m - wide / 2 - 14, y1 - u / 2 - 14, wide + 28, u + 28, "rgba(247,242,228,.35)", INK, 2);
  let x = m - wide / 2;
  nested.forEach((l) => {
    row(l, x + (l.length * u) / 2, y1, GOLD);
    x += l.length * u + gap;
  });
  const [cl, cr] = [a.x + a.w * 0.2, a.x + a.w * (small ? 0.72 : 0.74)];
  row(inner, cl, y2, "#E39AAE");
  row(flat, cr, y2, GOLD);
  const [one, two] = [v.of(inner), v.of(flat)];
  row([one], cl, y3, "#E39AAE");
  row([two], cr, y3, "#E39AAE");
  const d = u / 2 + 16;
  arrow([m - a.w * 0.12, y1 + d], [cl + 10, y2 - d + 6], small ? "inside" : "value inside", -1);
  arrow([m + a.w * 0.08, y1 + d], [cr - 6, y2 - d + 6], "brackets away", 1);
  arrow([cl, y2 + d - 6], [cl, y3 - d + 6], "value", 1);
  arrow([cr, y2 + d - 6], [cr, y3 - d + 6], "value", 1);
  const ok = Math.abs(one - two) < 1e-9;
  word(g, ok ? "=" : "≠", (cl + cr) / 2, y3 + px * 0.6, px * 2, INK, "center", 600);
  foot(pen, `a word of words, and ${v.name} as its value`, ok ? "both ways give the same" : "the two ways differ");
};

const hands = (pen) => {
  const { g, o, px } = pen;
  const a = above(pen);
  const [n, m] = [o.cells.length, o.cells[0].length];
  const t = still ? +(past(o, "apart") > 0) : ease(clamp(past(o, "apart") / 260));
  const label = px * 2;
  const s = Math.min((a.w - label) / (n * 1.45), (a.h - px * 2.4) / m);
  const step = s * (1 + 0.42 * t);
  const x0 = a.x + label + (a.w - label - step * (n - 1) - s) / 2;
  const y0 = a.y + (a.h - s * m - px * 2.4) / 2;
  o.cells.forEach((c, x) => {
    c.forEach((q, y) => {
      rect(g, x0 + x * step, y0 + y * s, s, s, INKS[q], LINE);
      o.spots.push({ x: x0 + x * step, y: y0 + y * s, w: s, h: s, act: () => (c[y] = (q + 1) % 3) });
    });
    rect(g, x0 + x * step, y0, s, s * m, null, INK, mix(1, 3, t));
    word(g, `a${"₁₂₃₄₅"[x]}`, x0 + x * step + s / 2, y0 + s * m + px * 1.5, px * 1.1, INK, "center", 600);
  });
  for (let y = 0; y < m; y++) word(g, `b${"₁₂₃₄"[y]}`, x0 - px * 0.6, y0 + (y + 0.5) * s + px * 0.35, px * 1.1, INK, "right", 600);
  foot(pen, t < 0.5 ? `a colour for each of ${n} · ${m} cells: 3²⁰ boards` : `a painted strip for each of ${n} columns: (3⁴)⁵ lists`, "3 486 784 401, either way");
  tip(pen, "Press a cell");
};

const cut = (pen) => {
  const { g, o, px } = pen;
  if (past(o, "again") > 0) return shades(pen);
  const a = above(pen);
  const label = px * 2;
  const s = Math.min((a.w - label) / (NX + 0.6), (a.h - px * 2.4) / NY);
  const x0 = a.x + label + (a.w - label - s * (NX + 0.6)) / 2;
  const y0 = a.y + (a.h - s * NY - px * 2.4) / 2;
  for (let x = 0; x < NX; x++) {
    const far = x >= o.split;
    for (let y = 0; y < NY; y++) rect(g, x0 + (x + (far ? 0.6 : 0)) * s, y0 + y * s, s, s, far ? GOLD : WINE, LINE);
    o.spots.push({ x: x0 + (x + (far ? 0.6 : 0)) * s, y: y0, w: s, h: s * NY, act: () => (o.split = clamp(far ? x + 1 : x, 1, NX - 1)) });
  }
  const p = o.split;
  word(g, p, x0 + (p * s) / 2, y0 + s * NY + px * 1.6, px * 1.2, INK, "center", 600);
  word(g, NX - p, x0 + (p + 0.6 + (NX - p) / 2) * s, y0 + s * NY + px * 1.6, px * 1.2, INK, "center", 600);
  word(g, NY, x0 - px * 0.7, y0 + (s * NY) / 2 + px * 0.4, px * 1.2, INK, "right", 600);
  foot(pen, "the whole, and its two parts", `(${p} + ${NX - p}) · ${NY} = ${p} · ${NY} + ${NX - p} · ${NY}`);
  return tip(pen, "Press a column to cut elsewhere");
};
