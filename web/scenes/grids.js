// Numbers a + bi and a + b√-5 as dots of a grid, the multiples of one of them as the same grid turned,
// discs that cover the plane or leave holes, and ideals that have one of two shapes.
import { clamp, hint, used } from "./engine.js";

const BACK = "#BFE6D3";
const INK = "#1C1836";
const RED = "#D81E5B";
const GOLD = "#FFB400";
const GREEN = "#0E7C5A";
const PAPER = "#EAF8F0";
const FACE = "Fraunces, serif";
const TAU = 2 * Math.PI;

// ── Numbers a + b·s with s² = -d ─────────────────────────────────────────────────────────────
const times = ([a, b], [c, e], d) => [a * c - d * b * e, a * e + b * c];
const norm = ([a, b], d) => a * a + d * b * b;
const minus = ([a, b], [c, e]) => [a - c, b - e];
/** The quotient, which need not lie in the grid. */
const over = (x, y, d) => {
  const q = times(x, [y[0], -y[1]], d);
  return q.map((v) => v / norm(y, d));
};
const whole = (q) => q.every((v) => Math.abs(v - Math.round(v)) < 1e-9);
/** The multiple of y nearest to x, and what is left. */
const divide = (x, y, d) => {
  const k = over(x, y, d).map(Math.round);
  return { k, rest: minus(x, times(k, y, d)) };
};
export const say = ([a, b], s) => {
  const sign = (v) => (v < 0 ? "−" : "");
  const part = Math.abs(b) === 1 ? s : `${Math.abs(b)}${s}`;
  if (!b) return `${sign(a)}${Math.abs(a)}`;
  if (!a) return `${sign(b)}${part}`;
  return `${sign(a)}${Math.abs(a)} ${b < 0 ? "−" : "+"} ${part}`;
};
/** The ideal that some numbers generate: a shortest number in it, and a second one that completes the cell. */
export const ideal = (numbers, d) => {
  const all = numbers.flatMap((x) => [x, times(x, [0, 1], d)]).filter((x) => x[0] || x[1]);
  // Euclid's algorithm on the second coordinates, then on the first.
  let rows = all;
  while (rows.filter((x) => x[1]).length > 1) {
    const least = rows.filter((x) => x[1]).reduce((m, x) => (Math.abs(x[1]) < Math.abs(m[1]) ? x : m));
    rows = rows.map((x) => (x === least ? x : minus(x, least.map((v) => v * Math.floor(x[1] / least[1]))))).filter((x) => x[0] || x[1]);
  }
  const gcd = (a, b) => (b ? gcd(b, a % b) : Math.abs(a));
  let u = [rows.filter((x) => !x[1]).reduce((g, x) => gcd(g, x[0]), 0), 0];
  let v = rows.find((x) => x[1]);
  // Gauss' reduction of a pair of vectors.
  const inner = (x, y) => x[0] * y[0] + d * x[1] * y[1];
  for (;;) {
    if (norm(u, d) > norm(v, d)) [u, v] = [v, u];
    const k = Math.round(inner(u, v) / norm(u, d));
    if (!k) break;
    v = minus(v, u.map((c) => c * k));
  }
  const size = Math.abs(u[0] * v[1] - u[1] * v[0]);
  return { u, v, size, plain: norm(u, d) === size };
};

const isPrime = (n) => {
  if (n < 2) return false;
  for (let k = 2; k * k <= n; k++) if (n % k === 0) return false;
  return true;
};
/** A number a + bi as a product of numbers that cannot be split, up to 1, -1, i, -i. */
export const split = (z) => {
  const out = [];
  let rest = z;
  for (let n = 2; norm(rest, 1) > 1 && n <= norm(rest, 1); n++)
    for (let a = 0; a * a <= n; a++) {
      const b = Math.round(Math.sqrt(n - a * a));
      if (a * a + b * b !== n) continue;
      for (const q of b && a ? [[a, b], [a, -b]] : [[a, b]])
        while (norm(rest, 1) > 1 && whole(over(rest, q, 1))) {
          out.push(q[0] ? q : [q[1], 0]);
          rest = over(rest, q, 1).map(Math.round);
        }
    }
  return out;
};
/** A number x² + 5y² or half of one: the shape of the ideal over a prime. */
export const kind = (p) => {
  for (const [times2, name] of [[1, "plain"], [2, "other"]])
    for (let y = 0; 5 * y * y <= times2 * p; y++) {
      const x = Math.round(Math.sqrt(times2 * p - 5 * y * y));
      if (x * x + 5 * y * y === times2 * p) return { name, x, y };
    }
  return { name: "none" };
};

const PRODUCTS = {
  pp: { I: [[2, 0], [1, 1]], J: [[2, 0], [1, 1]], text: "P · P = (2)" },
  pq: { I: [[2, 0], [1, 1]], J: [[3, 0], [1, 1]], text: "P · Q = (1 + s)" },
  qq: { I: [[3, 0], [1, 1]], J: [[3, 0], [1, -1]], text: "Q · Q′ = (3)" },
};

export default {
  setup() {
    const o = this;
    Object.assign(o, {
      a: [2, 1],
      c: [2, 1],
      b: [4, -1],
      gauss: [5, 0],
      hole: "cover",
      e: [2, 0],
      f: [1, 1],
      product: "pp",
      prime: 29,
      forty: 0,
      held: null,
      spots: [],
      k: 0,
    });
    const act = {
      cover: () => (o.hole = "cover"),
      split: () => (o.hole = "split"),
      ...Object.fromEntries(Object.keys(PRODUCTS).map((n) => [n, () => (o.product = n)])),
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
      used[`grids${o.k}`] = 1;
      s.act?.();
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
    const pen = { g, o, small, px: small ? 15 : 20, b: { ...o.r } };
    g.save();
    g.globalAlpha = clamp(1.6 - 2.6 * Math.abs(p - o.k));
    [multiples, discs, gauss, holes, shapes, product, table, forty][o.k](pen);
    g.restore();
  },
};

// ── Drawing ──────────────────────────────────────────────────────────────────────────────────
const word = (g, text, x, y, px, colour = INK, align = "center", weight = 400) => {
  g.font = `${weight} ${px}px ${FACE}`;
  g.textAlign = align;
  g.fillStyle = colour;
  g.fillText(text, x, y);
};
const ball = (g, x, y, r, colour, rim = null, width = 2) => {
  g.beginPath();
  g.arc(x, y, r, 0, TAU);
  g.fillStyle = colour;
  g.fill();
  if (!rim) return;
  g.strokeStyle = rim;
  g.lineWidth = width;
  g.stroke();
};
/** A sheet with the grid of all a + b√-d on it; `unit` is the length of 1. */
const sheet = (pen, d, unit, foot = 2.2) => {
  const { g, b, px } = pen;
  const H = b.h - px * foot * 1.4;
  const [cx, cy] = [b.x + b.w / 2, b.y + H / 2];
  const up = unit * Math.sqrt(d);
  const to = ([x, y]) => [cx + unit * x, cy - up * y];
  const reach = [Math.floor((b.w / 2 - 4) / unit), Math.floor((H / 2 - 4) / up)];
  const dots = [];
  for (let y = reach[1]; y >= -reach[1]; y--) for (let x = -reach[0]; x <= reach[0]; x++) dots.push([x, y]);
  g.save();
  g.beginPath();
  g.rect(b.x, b.y, b.w, H);
  g.clip();
  g.fillStyle = PAPER;
  g.fillRect(b.x, b.y, b.w, H);
  const snap = ([x, y]) => [clamp(Math.round((x - cx) / unit), -reach[0], reach[0]), clamp(Math.round((cy - y) / up), -reach[1], reach[1])];
  return { d, unit, to, reach, dots, snap, H, end: () => g.restore(), line: (i) => b.y + H + px * (1.35 + 1.4 * i) };
};
const grid = (pen, s, r = 2.6, colour = "rgba(28,24,54,.42)") => s.dots.forEach((z) => ball(pen.g, ...s.to(z), r, colour));
/** The cells of a net, every second one tinted. */
const net = (pen, s, u, v, colour) => {
  const { g } = pen;
  const n = 26;
  const at = (i, j) => s.to([i * u[0] + j * v[0], i * u[1] + j * v[1]]);
  g.beginPath();
  for (let i = -n; i < n; i++)
    for (let j = -n; j < n; j++) {
      if ((i + j) & 1) continue;
      const q = [at(i, j), at(i + 1, j), at(i + 1, j + 1), at(i, j + 1)];
      if (q.every((c) => c[0] < 0) || q.every((c) => c[0] > pen.o.w) || q.every((c) => c[1] < 0) || q.every((c) => c[1] > pen.o.h)) continue;
      q.forEach((c, k) => (k ? g.lineTo(...c) : g.moveTo(...c)));
      g.closePath();
    }
  g.fillStyle = colour;
  g.fill();
};
const handle = (pen, s, z, colour, set, key) => {
  const [x, y] = s.to(z);
  ball(pen.g, x, y, pen.small ? 10 : 13, colour, INK, 2.5);
  pen.o.spots.push({ x, y, r: 38, key, move: (at) => {
    const w = s.snap(at);
    if (w[0] || w[1]) set(w);
  } });
};
const origin = (pen, s) => {
  const [x, y] = s.to([0, 0]);
  word(pen.g, "0", x - pen.px * 0.6, y + pen.px * 0.95, pen.px * 0.9, INK, "center", 600);
};
const tip = (pen, s, text) => {
  const { g, o, b, px } = pen;
  if (used[`grids${o.k}`]) return;
  g.font = `600 ${px}px ${FACE}`;
  const w = g.measureText(text).width + px * 1.4;
  g.fillStyle = PAPER;
  g.fillRect(b.x + (b.w - w) / 2, b.y + px * 0.45, w, px * 1.7);
  hint(pen.g, `grids${pen.o.k}`, text, pen.b.x + pen.b.w / 2, pen.b.y + pen.px * 1.6, 1, INK, `600 ${pen.px}px ${FACE}`);
};

const multiples = (pen) => {
  const { g, o, b, small, px } = pen;
  const s = sheet(pen, 1, b.w / (small ? 13.2 : 17.2));
  const v = times(o.a, [0, 1], 1);
  net(pen, s, o.a, v, "rgba(255,180,0,.34)");
  grid(pen, s, small ? 2.2 : 3);
  s.dots.forEach((z) => whole(over(z, o.a, 1)) && ball(g, ...s.to(z), small ? 5 : 7, INK));
  handle(pen, s, o.a, GOLD, (z) => (o.a = z));
  origin(pen, s);
  tip(pen, s, "Drag the golden dot");
  s.end();
  const n = norm(o.a, 1);
  word(g, `the multiples of ${say(o.a, "i")}`, b.x + b.w / 2, s.line(0), px, INK, "center", 600);
  word(g, n === 1 ? "every number is a multiple" : `one in ${n} of all numbers`, b.x + b.w / 2, s.line(1), px);
};

const plate = (pen, s, centres, radius, colour) => {
  const { g } = pen;
  g.beginPath();
  for (const z of centres) {
    const [x, y] = s.to(z);
    g.moveTo(x + radius, y);
    g.arc(x, y, radius, 0, TAU);
  }
  g.fillStyle = colour;
  g.fill();
};
const near0 = (s, u, d, n = 9) => {
  const all = [];
  for (let i = -n; i <= n; i++) for (let j = -n; j <= n; j++) all.push(times([i, j], u, d));
  return all;
};
const discs = (pen) => {
  const { g, o, b, small, px } = pen;
  const s = sheet(pen, 1, b.w / (small ? 13.2 : 17.2));
  const r = Math.sqrt(norm(o.c, 1)) * s.unit;
  const centres = near0(s, o.c, 1, 14);
  g.save();
  g.globalAlpha *= 0.2;
  for (const z of centres) ball(g, ...s.to(z), r, GOLD);
  g.restore();
  for (const z of centres) {
    g.beginPath();
    g.arc(...s.to(z), r, 0, TAU);
    g.strokeStyle = "rgba(28,24,54,.3)";
    g.lineWidth = 1;
    g.stroke();
  }
  grid(pen, s, small ? 2.2 : 3);
  s.dots.forEach((z) => whole(over(z, o.c, 1)) && ball(g, ...s.to(z), small ? 5 : 7, INK));
  const { k, rest } = divide(o.b, o.c, 1);
  const foot = minus(o.b, rest);
  g.beginPath();
  g.moveTo(...s.to(foot));
  g.lineTo(...s.to(o.b));
  g.strokeStyle = RED;
  g.lineWidth = small ? 3 : 4;
  g.stroke();
  handle(pen, s, o.c, GOLD, (z) => norm(z, 1) < 26 && (o.c = z));
  handle(pen, s, o.b, RED, (z) => (o.b = z));
  origin(pen, s);
  tip(pen, s, "Drag α or β");
  s.end();
  const bracket = (z) => (z[0] && z[1] ? `(${say(z, "i")})` : say(z, "i"));
  word(g, `${say(o.b, "i")} = ${bracket(k)} · ${bracket(o.c)} ${rest[0] || rest[1] ? `+ ${bracket(rest)}` : ""}`, b.x + b.w / 2, s.line(0), px, INK, "center", 600);
  word(g, `norm of the remainder: ${norm(rest, 1)}, less than ${norm(o.c, 1)}`, b.x + b.w / 2, s.line(1), px);
};

const gauss = (pen) => {
  const { g, o, b, small, px } = pen;
  const s = sheet(pen, 1, b.w / (small ? 29.5 : 41.5));
  const r = s.unit * 0.46;
  for (const z of s.dots) {
    const n = norm(z, 1);
    const prime = isPrime(n) || (z[0] * z[1] === 0 && isPrime(Math.sqrt(n)) && Math.sqrt(n) % 4 === 3);
    const [x, y] = s.to(z);
    if (prime) {
      g.fillStyle = z[0] * z[1] === 0 ? RED : INK;
      g.fillRect(x - r, y - r, 2 * r, 2 * r);
    } else ball(g, x, y, small ? 0.9 : 1.3, "rgba(28,24,54,.35)");
    if (n > 1) o.spots.push({ x, y, r: s.unit * 0.9, act: () => (o.gauss = z), move: (at) => {
      const w = s.snap(at);
      if (norm(w, 1) > 1) o.gauss = w;
    } });
  }
  const [x, y] = s.to(o.gauss);
  ball(g, x, y, r * 1.5, "rgba(255,180,0,.75)", INK, 2);
  s.end();
  const q = split(o.gauss);
  const name = say(o.gauss, "i");
  if (q.length === 1) word(g, `${name} cannot be split`, b.x + b.w / 2, s.line(0), px, INK, "center", 600);
  else {
    // The factors are found up to a unit, and the unit goes to the front.
    const unit = over(o.gauss, q.reduce((u, v) => times(u, v, 1), [1, 0]), 1).map(Math.round);
    const u = unit[0] === 1 ? "" : unit[0] === -1 ? "−" : unit[1] === 1 ? "i · " : "−i · ";
    const text = q.map((z) => (z[1] ? `(${say(z, "i")})` : say(z, "i"))).join("");
    word(g, `${name} = ${u}${q.every((z) => !z[1]) ? q.map((z) => z[0]).join(" · ") : text}`, b.x + b.w / 2, s.line(0), px, INK, "center", 600);
  }
  word(g, `norm ${norm(o.gauss, 1)}`, b.x + b.w / 2, s.line(1), px);
  if (!used.grids2) hint(g, "grids2", "Touch a dot", b.x + b.w * 0.86, s.line(1), 1, INK, `600 ${px}px ${FACE}`);
};

const holes = (pen) => {
  const { g, o, b, small, px } = pen;
  const s = sheet(pen, 5, b.w / 7.4);
  if (o.hole === "cover") {
    g.fillStyle = RED;
    g.fillRect(b.x, b.y, b.w, s.H);
    const all = near0(s, [1, 0], 5, 7);
    plate(pen, s, all, s.unit, PAPER);
    for (const z of all) {
      g.beginPath();
      g.arc(...s.to(z), s.unit, 0, TAU);
      g.strokeStyle = "rgba(28,24,54,.3)";
      g.lineWidth = 1;
      g.stroke();
    }
  } else net(pen, s, [1, 0], [0, 1], "rgba(255,180,0,.2)");
  grid(pen, s, small ? 4 : 6, INK);
  if (o.hole === "split")
    for (const [z, colour] of [[[2, 0], GOLD], [[3, 0], GOLD], [[1, 1], RED], [[1, -1], RED]]) {
      const [x, y] = s.to(z);
      ball(g, x, y, small ? 11 : 15, colour, INK, 2.5);
      word(g, say(z, "s"), x, y - (small ? 17 : 24), px, INK, "center", 600);
    }
  origin(pen, s);
  s.end();
  const [one, two] = o.hole === "cover" ? ["Red is farther than 1 from every number", "of the grid a + bs, s = √−5"] : ["2 · 3 = (1 + s)(1 − s)", "norms 4, 9 and 6, 6, but no number has the norm 2 or 3"];
  word(g, one, b.x + b.w / 2, s.line(0), px * (small ? 0.95 : 1), INK, "center", 600);
  word(g, two, b.x + b.w / 2, s.line(1), px * (small ? 0.85 : 1));
};

const lattice = (pen, s, I, colour, r) => {
  const { g } = pen;
  const det = I.u[0] * I.v[1] - I.u[1] * I.v[0];
  s.dots.forEach((z) => {
    const i = (z[0] * I.v[1] - z[1] * I.v[0]) / det;
    const j = (I.u[0] * z[1] - I.u[1] * z[0]) / det;
    if (whole([i, j])) ball(g, ...s.to(z), r, colour);
  });
};
/** The cell that shows the shape: a rectangle for the whole grid, and for the other shape the net on α and the middle. */
const cell = (I, d) => [I.u, I.plain ? times(I.u, [0, 1], d) : times(I.u, [1, 1], d).map((v) => v / 2)];
const shapes = (pen) => {
  const { g, o, b, small, px } = pen;
  const s = sheet(pen, 5, b.w / (small ? 15.2 : 19.2));
  const I = ideal([o.e, o.f], 5);
  net(pen, s, ...cell(I, 5), I.plain ? "rgba(14,124,90,.32)" : "rgba(216,30,91,.3)");
  grid(pen, s, small ? 2 : 2.8);
  lattice(pen, s, I, INK, small ? 4.5 : 6.5);
  handle(pen, s, o.e, GOLD, (z) => (o.e = z));
  handle(pen, s, o.f, GOLD, (z) => (o.f = z));
  origin(pen, s);
  tip(pen, s, "Drag the golden dots");
  s.end();
  word(g, I.plain ? "the grid itself, turned and stretched" : "the other shape", b.x + b.w / 2, s.line(0), px, I.plain ? GREEN : RED, "center", 600);
  word(g, `(${say(o.e, "s")}, ${say(o.f, "s")})${I.plain ? ` = (${say(I.u, "s")})` : ""}, ${I.size === 1 ? "all numbers" : `one in ${I.size}`}`, b.x + b.w / 2, s.line(1), px);
};

const product = (pen) => {
  const { g, o, b, small, px } = pen;
  const { I, J, text } = PRODUCTS[o.product];
  const all = I.flatMap((x) => J.map((y) => times(x, y, 5)));
  const [A, B, C] = [ideal(I, 5), ideal(J, 5), ideal(all, 5)];
  const full = b;
  const names = text.split(" = ")[0].split(" · ");
  // Two small sheets for the factors, and a large one for the product.
  const gap = small ? 10 : 18;
  const half = (b.w - gap) / 2;
  const top = b.h * 0.34;
  [[A, 0, names[0]], [B, 1, names[1]]].forEach(([K, i, name]) => {
    const q = { ...pen, b: { x: full.x + i * (half + gap), y: full.y, w: half, h: top } };
    const s = sheet(q, 5, half / (small ? 9 : 11), 1.05);
    net(q, s, ...cell(K, 5), "rgba(216,30,91,.3)");
    grid(q, s, small ? 1.4 : 2);
    lattice(q, s, K, INK, small ? 3 : 4.4);
    s.end();
    word(g, name, q.b.x + half / 2, s.line(0) + 2, px, RED, "center", 600);
  });
  const q = { ...pen, b: { x: full.x, y: full.y + top + gap, w: full.w, h: full.h - top - gap } };
  const s = sheet(q, 5, b.w / (small ? 17 : 21), 1.1);
  net(q, s, ...cell(C, 5), "rgba(14,124,90,.32)");
  grid(q, s, small ? 1.8 : 2.6);
  lattice(q, s, C, INK, small ? 4 : 6);
  s.end();
  word(g, `${text}, s = √−5`, full.x + full.w / 2, s.line(0) + 2, px, GREEN, "center", 600);
};

const table = (pen) => {
  const { g, o, b, small, px } = pen;
  const rows = small ? 14 : 18;
  const w = b.w / 20;
  const h = Math.min((b.h - px * 4.4) / rows, w * 1.1);
  for (const [r, colour] of [[1, GREEN], [9, GREEN], [3, RED], [7, RED]]) {
    g.save();
    g.globalAlpha *= 0.13;
    g.fillStyle = colour;
    g.fillRect(b.x + (r - 1) * w, b.y, w, h * rows);
    g.restore();
  }
  for (let n = 1; n <= rows * 20; n++) {
    const [x, y] = [b.x + ((n - 1) % 20) * w, b.y + Math.floor((n - 1) / 20) * h];
    if (!isPrime(n)) {
      ball(g, x + w / 2, y + h / 2, 1, "rgba(28,24,54,.35)");
      continue;
    }
    const k = n === 2 || n === 5 ? "none" : kind(n).name;
    g.fillStyle = k === "plain" ? GREEN : k === "other" ? RED : "rgba(28,24,54,.3)";
    g.fillRect(x + 1, y + 1, w - 2, h - 2);
    if (n === o.prime) {
      g.strokeStyle = GOLD;
      g.lineWidth = small ? 3 : 4;
      g.strokeRect(x, y, w, h);
    }
    if (w > 24) word(g, String(n), x + w / 2, y + h * 0.66, Math.min(13.5, h * 0.5), k === "none" ? INK : "#fff");
    o.spots.push({ x: x + w / 2, y: y + h / 2, r: Math.max(w, 18), act: () => (o.prime = n) });
  }
  const { name, x, y } = kind(o.prime);
  const p = o.prime;
  const y0 = b.y + h * rows + px * 1.7;
  const square = (v) => (v === 1 ? "1" : `${v}²`);
  const sum = `${square(x)} + 5 · ${square(y)}`;
  const text = p === 2 || p === 5 ? `${p} stands apart` : name === "plain" ? `${p} = ${sum}` : name === "other" ? `2 · ${p} = ${sum}` : `${p} divides no n² + 5`;
  word(g, text, b.x + b.w / 2, y0, px * 1.15, name === "plain" && p !== 5 ? GREEN : name === "other" && p !== 2 && p !== 5 ? RED : INK, "center", 600);
  word(g, `${p} leaves ${p % 20} on division by 20`, b.x + b.w / 2, y0 + px * 1.5, px);
};

const forty = (pen) => {
  const { g, o, b, small, px } = pen;
  const w = b.w / 7;
  const h = Math.min((b.h - px * 4.4) / 6, w * 0.86);
  for (let x = 0; x < 42; x++) {
    const v = x * x + x + 41;
    const [u, t] = [b.x + (x % 7) * w, b.y + Math.floor(x / 7) * h];
    const prime = isPrime(v);
    g.fillStyle = prime ? PAPER : RED;
    g.fillRect(u + 2, t + 2, w - 4, h - 4);
    if (x === o.forty) {
      g.strokeStyle = INK;
      g.lineWidth = 3;
      g.strokeRect(u + 2, t + 2, w - 4, h - 4);
    }
    word(g, String(v), u + w / 2, t + h * 0.62, Math.min(small ? 16 : 24, h * 0.42), prime ? INK : "#fff", "center", 600);
    o.spots.push({ x: u + w / 2, y: t + h / 2, r: w * 0.6, act: () => (o.forty = x) });
  }
  const x = o.forty;
  const v = x * x + x + 41;
  const y0 = b.y + h * 6 + px * 1.7;
  word(g, `${x}² + ${x} + 41 = ${v}`, b.x + b.w / 2, y0, px * 1.15, INK, "center", 600);
  word(g, isPrime(v) ? "a prime number" : x === 40 ? "= 41 · 41" : "= 41 · 43", b.x + b.w / 2, y0 + px * 1.5, px, isPrime(v) ? GREEN : RED);
};
