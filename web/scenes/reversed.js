// The turn of the atlas "Upside down". In every place there is a table of yes and no; green is what one chooses,
// red is its partner, and the beam below shows how the one rises when the other sinks.
import { clamp, ease, hint, mix, past, still, used } from "./engine.js";

const PAPER = "#F6D6DE";
const CARD = "#FFF6F4";
const INK = "#14342B";
const GREEN = "#0B7350";
const LIGHT = "#A9DDC6";
const RED = "#C0123F";
const ROSE = "#F6A9B8";
const FAINT = "#DDBFC4";
const FACE = "Newsreader, serif";
const TAU = 2 * Math.PI;
const twelve = [...Array(12).keys()];

// ── A table of yes and no ────────────────────────────────────────────────────────────────────
/** The columns in which all chosen rows say yes. */
export const partner = (rel, rows, m) => [...Array(m).keys()].filter((k) => rows.every((h) => rel(h, k)));
export const turned = (rel) => (a, b) => rel(b, a);
/** There and back. */
export const closed = (rel, rows, n, m) => partner(turned(rel), partner(rel, rows, m), n);
export const clockRel = (h, k) => (h * k) % 12 === 0;

// ── Worlds ───────────────────────────────────────────────────────────────────────────────────
const [R, W, L] = [1, 2, 4];
export const SENTENCES = [
  ["It rains", (w) => w & R], ["There is wind", (w) => w & W], ["The lamp is on", (w) => w & L],
  ["It does not rain", (w) => !(w & R)], ["There is no wind", (w) => !(w & W)], ["The lamp is off", (w) => !(w & L)],
  ["Rain or wind, or both", (w) => w & (R | W)], ["Rain and wind", (w) => (w & R) && w & W],
  ["If rain, then wind", (w) => !(w & R) || w & W], ["If wind, then the lamp", (w) => !(w & W) || w & L],
  ["If rain, then the lamp", (w) => !(w & R) || w & L], ["Not all three at once", (w) => w !== 7],
];
export const truth = (s, w) => !!SENTENCES[s][1](w);

// ── Waves ────────────────────────────────────────────────────────────────────────────────────
/** How strong the wave k is in the function that is 1 at the given hours. */
export const share = (hours, k) => Math.hypot(hours.reduce((s, h) => s + Math.cos((TAU * h * k) / 12), 0), hours.reduce((s, h) => s + Math.sin((TAU * h * k) / 12), 0));

// ── The field with 4096 elements ─────────────────────────────────────────────────────────────
/** Elements are polynomials over the field with two elements, modulo x¹² + x³ + 1, written as numbers. */
export const times = (a, b) => {
  let r = 0;
  for (; b; b >>= 1) {
    if (b & 1) r ^= a;
    a <<= 1;
    if (a >> 12) a ^= 0b1000000001001;
  }
  return r;
};
/** After how many squarings an element is back for the first time. */
export const returns = (x) => {
  let y = x;
  for (let k = 1; ; k++) {
    y = times(y, y);
    if (y === x) return k;
  }
};
let field = null;
/** Each element has a place in a square of 64 by 64: small fields lie in the lower left corner. */
const elements = () => {
  if (field) return field;
  const after = [...Array(4096).keys()].map(returns);
  const order = [...Array(4096).keys()].sort((a, b) => after[a] - after[b] || a - b);
  const seats = [...Array(4096).keys()].sort((a, b) => {
    const [p, q] = [a, b].map((s) => Math.max(s % 64, s >> 6));
    return p - q || a - b;
  });
  const seat = [];
  const who = [];
  order.forEach((x, i) => {
    seat[x] = seats[i];
    who[seats[i]] = x;
  });
  return (field = { after, seat, who });
};

// ── Bodies ───────────────────────────────────────────────────────────────────────────────────
/** Points are kept on a fine grid. Then the products of coordinates below 2⁵ are exact, and so is each sign that is asked for below. */
const FINE = 2 ** 20;
export const onGrid = (p) => p.map((t) => Math.round(t * FINE) / FINE + 0);
/** The convex hull, against the clock: only its corners, also if it is a segment or a point. */
export const hull = (points) => {
  const p = [...new Map(points.map(onGrid).map((q) => [q.join(), q])).values()].sort((a, b) => a[0] - b[0] || a[1] - b[1]);
  if (p.length < 2) return p;
  const half = (l) => {
    const s = [];
    for (const q of l) {
      while (s.length > 1 && (s.at(-1)[0] - s.at(-2)[0]) * (q[1] - s.at(-2)[1]) - (s.at(-1)[1] - s.at(-2)[1]) * (q[0] - s.at(-2)[0]) <= 0) s.pop();
      s.push(q);
    }
    return s.slice(0, -1);
  };
  return [...half(p), ...half(p.reverse())];
};
/** All places y with x·y ≤ 1 for each given x, inside a very large square. */
export const polar = (points, far = 60) =>
  points.reduce((l, [a, b]) => {
    const v = ([x, y]) => 1 - a * x - b * y;
    return l.flatMap((q, i) => {
      const r = l[(i + 1) % l.length];
      const [s, t] = [v(q), v(r)];
      const cut = s < 0 !== t < 0 ? [[mix(q[0], r[0], s / (s - t)), mix(q[1], r[1], s / (s - t))]] : [];
      return s >= 0 ? [q, ...cut] : cut;
    });
  }, [[-far, -far], [far, -far], [far, far], [-far, far]]);
/** The same if the middle lies inside the hull k: the corners belong to the sides of k, however far out they are.
 *  Otherwise null, for then the places have no end. */
export const bounded = (k) => {
  const l = k.map(([a, b], i) => {
    const [c, d] = k[(i + 1) % k.length];
    const n = a * d - b * c;
    return [(d - b) / n, (a - c) / n, n];
  });
  return k.length > 2 && l.every((q) => q[2] > 0) ? l.map(([x, y]) => [x, y]) : null;
};
export const size = (l) => l.reduce((s, p, i) => s + p[0] * l[(i + 1) % l.length][1] - p[1] * l[(i + 1) % l.length][0], 0) / 2;

// ── Drawing ──────────────────────────────────────────────────────────────────────────────────
const word = (g, t, x, y, px, colour = INK, weight = 400, align = "center", room = Infinity) => {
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
const shape = (g, l, colour, alpha = 1) => {
  g.save();
  g.globalAlpha *= alpha;
  trace(g, l);
  g.closePath();
  g.fillStyle = colour;
  g.fill();
  g.restore();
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
const many = (n, one, more = `${one}s`) => `${n} ${n === 1 ? one : more}`;

/** A table: where its cells are, and how it is drawn. */
const grid = (b, n, m, side) => {
  const c = Math.min((b.w - side) / m, b.h / (n + 1));
  const w = side + c * m;
  return { c, x: b.x + (b.w - w) / 2 + side, y: b.y + (b.h - c * (n + 1)) / 2 + c, side };
};
const sheet = (pen, q, n, m, rel, A, rowName, colName) => {
  const { g } = pen;
  const { c, x, y, side } = q;
  const B = partner(rel, A, m);
  const C = closed(rel, A, n, m);
  g.fillStyle = CARD;
  g.fillRect(x, y, c * m, c * n);
  A.forEach((h) => {
    g.fillStyle = LIGHT;
    g.fillRect(x, y + h * c, c * m, c);
  });
  g.save();
  g.globalAlpha *= 0.62;
  B.forEach((k) => {
    g.fillStyle = ROSE;
    g.fillRect(x + k * c, y, c, c * n);
  });
  g.restore();
  for (let i = 0; i <= n; i++) line(g, [[x, y + i * c], [x + c * m, y + i * c]], FAINT, 1);
  for (let i = 0; i <= m; i++) line(g, [[x + i * c, y], [x + i * c, y + c * n]], FAINT, 1);
  for (let h = 0; h < n; h++)
    for (let k = 0; k < m; k++) if (rel(h, k)) dot(g, x + (k + 0.5) * c, y + (h + 0.5) * c, c * 0.2, INK);
  for (let h = 0; h < n; h++) rowName(h, x - 0, y + (h + 0.5) * c, A.includes(h) ? "in" : C.includes(h) ? "along" : "", side);
  for (let k = 0; k < m; k++) colName(k, x + (k + 0.5) * c, y - c * 0.5, B.includes(k));
  return { B, C };
};
const numberRow = (pen, q) => (h, x, y, how) => {
  const r = q.c * 0.4;
  if (how) dot(pen.g, x - q.c * 0.7, y, r, how === "in" ? GREEN : CARD, GREEN, 2);
  word(pen.g, String(h), x - q.c * 0.7, y + q.c * 0.17, q.c * 0.5, how === "in" ? "#FFFFFF" : how ? GREEN : INK, 500);
};
const numberCol = (pen, q) => (k, x, y, on) => {
  if (on) dot(pen.g, x, y, q.c * 0.4, RED);
  word(pen.g, String(k), x, y + q.c * 0.17, q.c * 0.5, on ? "#FFFFFF" : INK, 500);
};

/** The beam: two amounts, and which of them is the larger one. */
const beam = (pen, f, left, right, a, b) => {
  const { g, o, narrow } = pen;
  const px = narrow ? 14 : 19;
  const to = clamp(0.34 * (Math.log(Math.max(a, 0.3)) - Math.log(Math.max(b, 0.3))), -1, 1) * 0.2;
  o.tilt = still ? to : mix(o.tilt ?? to, to, 1 - Math.exp(-pen.dt * 6));
  const [cx, cy] = [f.x + f.w / 2, f.y + f.h * 0.42];
  const l = Math.min(f.w * 0.16, 90);
  const [x, y] = [l * Math.cos(o.tilt), l * Math.sin(o.tilt)];
  shape(g, [[cx, cy + 2], [cx - 9, cy + f.h * 0.34], [cx + 9, cy + f.h * 0.34]], INK);
  // The larger amount stands higher.
  line(g, [[cx - x, cy - y], [cx + x, cy + y]], INK, narrow ? 3 : 4);
  dot(g, cx - x, cy - y, narrow ? 7 : 10, GREEN);
  dot(g, cx + x, cy + y, narrow ? 7 : 10, RED);
  const room = f.w / 2 - l - 24;
  word(g, left, cx - l - 18, cy - y + px * 0.35, px, GREEN, 600, "right", room);
  word(g, right, cx + l + 18, cy + y + px * 0.35, px, RED, 600, "left", room);
};

/** A clock with twelve hours; those of the pattern are joined. */
const place = (c, h, k = 1) => [c.x + c.r * k * Math.sin((TAU * h) / 12), c.y - c.r * k * Math.cos((TAU * h) / 12)];
const face = (g, c, set, colour, soft, plain = false) => {
  dot(g, c.x, c.y, c.r * 1.2, CARD, FAINT, 1.5);
  const l = set.map((h) => place(c, h, 0.8));
  if (!plain && l.length > 2) shape(g, l, soft);
  if (!plain && l.length > 1) line(g, [...l, l[0]], colour, Math.max(1.5, c.r * 0.025));
  twelve.forEach((h) => {
    const on = set.includes(h);
    const [x, y] = place(c, h);
    if (on) dot(g, x, y, c.r * 0.14, colour);
    if (c.r > 46) word(g, String(h), x, y + c.r * 0.055, c.r * 0.155, on ? "#FFFFFF" : INK, 500);
    else if (!on) dot(g, x, y, c.r * 0.045, INK);
  });
};
const two = (b, narrow) => {
  const r = Math.min(b.w / 5.1, b.h / 2.5);
  const y = b.y + b.h / 2;
  return [{ x: b.x + b.w * 0.25 - (narrow ? 2 : 4), y, r }, { x: b.x + b.w * 0.75 + (narrow ? 2 : 4), y, r }];
};
const hourAt = (c, q) => {
  const d = Math.hypot(q[0] - c.x, q[1] - c.y);
  if (d < c.r * 0.5 || d > c.r * 1.35) return -1;
  return (Math.round((Math.atan2(q[0] - c.x, c.y - q[1]) / TAU) * 12) + 12) % 12;
};
const toggled = (l, h) => (l.includes(h) ? l.filter((x) => x !== h) : [...l, h].sort((a, b) => a - b));

// ── The pictures ─────────────────────────────────────────────────────────────────────────────
const table = {
  rel: (o) => (o.seat && o.strange ? (h, k) => o.strange[h * 12 + k] : clockRel),
  draw: (pen, b) => {
    const { o } = pen;
    const q = grid(b, 12, 12, b.w * 0.09);
    const rel = table.rel(o);
    const { B, C } = sheet(pen, q, 12, 12, rel, o.A, numberRow(pen, q), numberCol(pen, q));
    const more = C.length - o.A.length;
    return [`${many(o.A.length, "row")}${o.seat && more ? `, and ${more} along` : ""}`, many(B.length, "column"), o.A.length, B.length];
  },
  press: (o, q, b) => {
    const t = grid(b, 12, 12, b.w * 0.09);
    const h = Math.floor((q[1] - t.y) / t.c);
    if (h < 0 || h > 11 || q[0] < t.x - t.c * 1.4 || q[0] > t.x + 12 * t.c) return false;
    o.A = toggled(o.A, h);
    return true;
  },
  hint: "Press a row",
};

const clocks = {
  draw: (pen, b) => {
    const { g, o, narrow } = pen;
    const [c, d] = two(b, narrow);
    const A = closed(clockRel, o.H, 12, 12);
    const B = partner(clockRel, A, 12);
    face(g, c, A, GREEN, LIGHT);
    face(g, d, B, RED, ROSE);
    const px = narrow ? 14 : 18;
    word(g, `${A.length} · ${B.length} = 12`, b.x + b.w / 2, c.y + c.r * 1.2 + px * 2.2, px * 1.3, INK, 600);
    return [many(A.length, "hour"), many(B.length, "question"), A.length, B.length];
  },
  press: (o, q, b) => {
    const h = hourAt(two(b, o.narrow)[0], q);
    if (h < 0) return false;
    // Whoever is in the pattern already begins a new one.
    o.H = closed(clockRel, o.H, 12, 12).includes(h) ? [h] : [...o.H, h];
    return true;
  },
  hint: "Press an hour",
};

const waves = {
  draw: (pen, b) => {
    const { g, o, narrow } = pen;
    const [c, d] = two(b, narrow);
    face(g, c, o.F, GREEN, LIGHT, true);
    const v = twelve.map((k) => share(o.F, k));
    const top = Math.max(1, ...v);
    const on = twelve.filter((k) => v[k] > 1e-9);
    dot(g, d.x, d.y, d.r * 1.2, CARD, FAINT, 1.5);
    on.forEach((k) => line(g, [place(d, k, 0.16), place(d, k, 0.16 + (0.62 * v[k]) / top)], RED, d.r * 0.09));
    twelve.forEach((k) => {
      const [x, y] = place(d, k);
      if (on.includes(k)) dot(g, x, y, d.r * 0.14, RED);
      if (d.r > 46) word(g, String(k), x, y + d.r * 0.055, d.r * 0.155, on.includes(k) ? "#FFFFFF" : INK, 500);
    });
    const [s, t] = [o.F.length, on.length];
    const px = narrow ? 14 : 18;
    word(g, s ? `${s} · ${t} = ${s * t}${s * t === 12 ? "" : " ≥ 12"}` : "f is 0 everywhere", b.x + b.w / 2, c.y + c.r * 1.2 + px * 2.2, px * 1.3, INK, 600);
    return [many(s, "hour"), many(t, "wave"), s, t];
  },
  press: (o, q, b) => {
    const h = hourAt(two(b, o.narrow)[0], q);
    if (h < 0) return false;
    o.F = toggled(o.F, h);
    return true;
  },
  hint: "Press hours on the left",
};

const DYES = ["#0B7350", "#C0123F", "#E08A00", "#3565B8", "#7A3FA0", "#14342B", "#5E9E2E", "#D9648C", "#A8743A", "#2A9BA8", "#8F8F2A", "#8A8A8A"];
/** A thread that goes round m times before it closes, over a circle of radius 1. */
export const winding = (m, t) => {
  const f = t / m;
  return [(1 + 0.4 * Math.cos(f)) * Math.cos(t), (1 + 0.4 * Math.cos(f)) * Math.sin(t), 1.15 + 0.5 * Math.sin(f)];
};
const coil = {
  one: ({ g, narrow }, c, m, colours, t, count) => {
    const at = ([x, y, z]) => [c.x + x * c.r, c.y + y * c.r * 0.36 - (z * 1.5 - 1.1) * c.r];
    const depth = ([, y]) => y;
    const steps = 72 * m;
    const bits = [];
    for (let i = 0; i < steps; i++) {
      const p = winding(m, (TAU * i) / 72);
      const q = winding(m, (TAU * (i + 1)) / 72);
      bits.push([depth(p), at(p), at(q)]);
    }
    bits.sort((p, q) => p[0] - q[0]);
    line(g, [...Array(73).keys()].map((i) => at([Math.cos((TAU * i) / 72), Math.sin((TAU * i) / 72), 0])), INK, narrow ? 2 : 3);
    for (const [y, p, q] of bits) {
      const s = 0.6 + 0.25 * y;
      for (const [colour, wide] of [[PAPER, (narrow ? 1.6 : 2.8) * s + 2], [INK, (narrow ? 1.6 : 2.8) * s]]) {
        trace(g, [p, colour === PAPER ? q : [q[0] + (q[0] - p[0]) * 0.12, q[1] + (q[1] - p[1]) * 0.12]]);
        g.lineCap = "butt";
        g.strokeStyle = colour;
        g.lineWidth = wide;
        g.stroke();
      }
    }
    line(g, [at([Math.cos(t), Math.sin(t), 0]), at([Math.cos(t), Math.sin(t), 1.65])], FAINT, 1.5, [3, 4]);
    for (let j = 0; j < count; j++) dot(g, ...at(winding(m, t + TAU * j)), narrow ? 4.5 : 7, colours(j), CARD, 1.5);
    dot(g, ...at([Math.cos(t), Math.sin(t), 0]), narrow ? 4 : 6, INK);
  },
  draw: (pen, b) => {
    const { g, o, ms, narrow } = pen;
    const m = 12 / o.glue;
    const r = Math.min(b.w / 5.8, b.h / 4);
    const y = b.y + b.h * 0.55;
    const t = still ? 1.2 : ms / 1700;
    // After one round each hour has become the next, and the colours go along with it.
    const u = t % (TAU * 12);
    coil.one(pen, { x: b.x + b.w * 0.25, y, r }, 12, (j) => DYES[j % m], u, 12);
    coil.one(pen, { x: b.x + b.w * 0.76, y, r }, m, (j) => DYES[j % m], u, m);
    const px = narrow ? 13 : 17;
    word(g, "12 rounds", b.x + b.w * 0.25, y + r * 1.95, px);
    word(g, many(m, "round"), b.x + b.w * 0.76, y + r * 1.95, px);
    const [x0, x1] = [b.x + b.w * 0.485, b.x + b.w * 0.535];
    line(g, [[x0, y], [x1, y], [x1 - 7, y - 6]], INK, 2);
    line(g, [[x1, y], [x1 - 7, y + 6]], INK, 2);
    return [`${many(o.glue, "hour")} glued`, many(m, "round"), o.glue, m];
  },
};

/** Where the row number i of 64 begins: the first ones are large, so that small fields can be seen. */
const rise = (i) => Math.sqrt(i / 64);
const squares = {
  frame: (b) => {
    const s = Math.min(b.w, b.h);
    return { x: b.x + (b.w - s) / 2, y: b.y + (b.h - s) / 2, s };
  },
  draw: ({ g, o, narrow }, b) => {
    const f = squares.frame(b);
    const { after, seat, who } = elements();
    if (o.fieldKey !== o.k) {
      o.fieldKey = o.k;
      o.fieldCv ??= Object.assign(document.createElement("canvas"), { width: 1024, height: 1024 });
      const h = o.fieldCv.getContext("2d");
      h.fillStyle = PAPER;
      h.fillRect(0, 0, 1024, 1024);
      who.forEach((x, s) => {
        h.fillStyle = o.k % after[x] === 0 ? RED : "#3E6257";
        const [i, j] = [s % 64, s >> 6];
        const [x0, x1, y0, y1] = [i, i + 1, j, j + 1].map((t) => 1024 * rise(t));
        h.fillRect(x0 + 1, 1024 - y1 + 1, x1 - x0 - 2, y1 - y0 - 2);
      });
    }
    g.imageSmoothingQuality = "high";
    g.drawImage(o.fieldCv, f.x, f.y, f.s, f.s);
    const at = (x) => [f.x + ((rise(seat[x] % 64) + rise((seat[x] % 64) + 1)) / 2) * f.s, f.y + (1 - (rise(seat[x] >> 6) + rise((seat[x] >> 6) + 1)) / 2) * f.s];
    const orbit = [o.x];
    for (let y = times(o.x, o.x); y !== o.x; y = times(y, y)) orbit.push(y);
    const l = orbit.map(at);
    line(g, [...l, l[0]], CARD, narrow ? 3.5 : 5);
    line(g, [...l, l[0]], INK, narrow ? 1.5 : 2);
    l.forEach((q, i) => dot(g, ...q, i ? (narrow ? 3 : 4.5) : narrow ? 5 : 7.5, i ? CARD : "#FFCF3F", INK, 1.5));
    const n = after.filter((a) => o.k % a === 0).length;
    return [`left alone by ${many(12 / o.k, "map")}`, many(n, "element"), 12 / o.k, n];
  },
  press: (o, q, b) => {
    const f = squares.frame(b);
    const [i, j] = [(q[0] - f.x) / f.s, 1 - (q[1] - f.y) / f.s].map((t) => (t < 0 ? -1 : Math.floor(64 * t * t)));
    if (i < 0 || i > 63 || j < 0 || j > 63) return false;
    o.x = elements().who[i + 64 * j];
    return true;
  },
  hint: "Press an element",
};

const WIDE = 1.75;
/** There is room for so many points. Another one is not taken, for it must not push out an earlier one. */
const MOST = 12;
const zeros = {
  frame: squares.frame,
  draw: ({ g, o, narrow }, b) => {
    const f = squares.frame(b);
    const N = 240;
    const key = JSON.stringify(o.Z);
    if (o.zeroKey !== key) {
      o.zeroKey = key;
      o.zeroCv ??= Object.assign(document.createElement("canvas"), { width: N, height: N });
      const h = o.zeroCv.getContext("2d");
      const img = h.createImageData(N, N);
      for (let j = 0; j < N; j++)
        for (let i = 0; i < N; i++) {
          const [x, y] = [((i + 0.5) / N) * 2 * WIDE - WIDE, WIDE - ((j + 0.5) / N) * 2 * WIDE];
          let v = 1;
          for (const [a, c] of o.Z) v *= Math.hypot(x - a, y - c);
          // Lines of equal size, each for twice the one before.
          const l = Math.log2(v + 1e-9);
          const t = clamp((l + 4) / 9);
          const e = o.Z.length ? 1 - 0.2 * clamp(1 - Math.abs(l - Math.round(l)) / 0.07) : 1;
          img.data.set([mix(12, 255, t) * e, mix(62, 246, t) * e, mix(48, 240, t) * e, 255], 4 * (i + j * N));
        }
      h.putImageData(img, 0, 0);
    }
    g.imageSmoothingQuality = "high";
    g.drawImage(o.zeroCv, f.x, f.y, f.s, f.s);
    g.strokeStyle = INK;
    g.lineWidth = 1.5;
    g.strokeRect(f.x, f.y, f.s, f.s);
    const at = (x, y) => [f.x + ((x + WIDE) / (2 * WIDE)) * f.s, f.y + ((WIDE - y) / (2 * WIDE)) * f.s];
    line(g, [at(-WIDE, 0), at(WIDE, 0)], "rgba(20,52,43,.35)", 1);
    line(g, [at(0, -WIDE), at(0, WIDE)], "rgba(20,52,43,.35)", 1);
    o.Z.forEach(([x, y]) => dot(g, ...at(x, y), narrow ? 6 : 9, LIGHT, INK, 2));
    const n = o.Z.length;
    // There are infinitely many polynomials in any case: the beam only shows the direction.
    return [n < MOST ? many(n, "point") : `${n} points, no room for more`, n ? `multiples of a polynomial of degree ${n}` : "all polynomials", n + 1, 6 / (n + 1)];
  },
  press: (o, q, b) => {
    const f = squares.frame(b);
    const [x, y] = [((q[0] - f.x) / f.s) * 2 * WIDE - WIDE, WIDE - ((q[1] - f.y) / f.s) * 2 * WIDE];
    if (Math.max(Math.abs(x), Math.abs(y)) > WIDE) return false;
    const i = o.Z.findIndex(([a, c]) => ((Math.hypot(a - x, c - y) * f.s) / WIDE) / 2 < 16);
    if (i >= 0) o.Z = o.Z.filter((_, j) => j !== i);
    else if (o.Z.length < MOST) o.Z = [...o.Z, [x, y]];
    else return false;
    return true;
  },
  hint: "Press a point",
};

const worlds = {
  grid: (b) => grid(b, 12, 8, Math.min(b.w * 0.48, 250)),
  draw: (pen, b) => {
    const { g, o } = pen;
    const q = worlds.grid(b);
    const px = Math.min(q.c * 0.46, 18);
    const row = (s, x, y, how) => {
      const wide = q.side - 6;
      if (how) {
        g.fillStyle = how === "in" ? GREEN : CARD;
        g.strokeStyle = GREEN;
        g.lineWidth = 1.5;
        g.fillRect(x - wide, y - q.c * 0.42, wide - 5, q.c * 0.84);
        g.strokeRect(x - wide, y - q.c * 0.42, wide - 5, q.c * 0.84);
      }
      word(g, SENTENCES[s][0], x - 12, y + px * 0.35, px, how === "in" ? "#FFFFFF" : how ? GREEN : INK, 500, "right", wide - 14);
    };
    const col = (w, x, y, on) => {
      if (on) {
        g.fillStyle = RED;
        g.fillRect(x - q.c * 0.45, y - q.c * 0.45, q.c * 0.9, q.c * 0.9);
      }
      ["R", "W", "L"].forEach((t, i) => {
        const yes = w & (1 << i);
        word(g, yes ? t : "·", x + (i - 1) * q.c * 0.29, y + q.c * 0.13, q.c * 0.33, on ? "#FFFFFF" : INK, 600);
      });
    };
    const { B, C } = sheet(pen, q, 12, 8, truth, o.S, row, col);
    return [many(C.length, "sentence follows", "sentences follow"), B.length ? many(B.length, "world") : "no world", C.length, B.length];
  },
  press: (o, q, b) => {
    const t = worlds.grid(b);
    const h = Math.floor((q[1] - t.y) / t.c);
    if (h < 0 || h > 11 || q[0] < t.x - t.side || q[0] > t.x + 8 * t.c) return false;
    o.S = toggled(o.S, h);
    return true;
  },
  hint: "Press a sentence",
};

const bodies = {
  frame: (b) => ({ x: b.x + b.w / 2, y: b.y + b.h / 2, u: Math.min(b.w, b.h) / 5 }),
  draw: ({ g, o, narrow }, b) => {
    const f = bodies.frame(b);
    const at = ([x, y]) => [f.x + x * f.u, f.y - y * f.u];
    const K = hull(o.P);
    const end = bounded(K);
    const D = end ?? polar(K);
    g.save();
    g.beginPath();
    g.rect(b.x, b.y, b.w, b.h);
    g.clip();
    g.fillStyle = CARD;
    g.fillRect(b.x, b.y, b.w, b.h);
    line(g, [[b.x, f.y], [b.x + b.w, f.y]], FAINT, 1);
    line(g, [[f.x, b.y], [f.x, b.y + b.h]], FAINT, 1);
    const [k, d] = [K.map(at), D.map(at)];
    shape(g, d, ROSE, 0.75);
    shape(g, k, LIGHT, 0.75);
    line(g, [...d, d[0]], RED, narrow ? 2.5 : 4);
    line(g, [...k, k[0]], GREEN, narrow ? 2.5 : 4);
    // The corner that one holds, and its side.
    const h = o.P[o.grip];
    if (h && Math.hypot(...h) > 0.05 && K.some((q) => Math.hypot(q[0] - h[0], q[1] - h[1]) < 1e-9)) {
      const l = Math.hypot(...h);
      const m = [h[0] / l / l, h[1] / l / l];
      const s = [-h[1] / l, h[0] / l];
      line(g, [at([m[0] - 9 * s[0], m[1] - 9 * s[1]]), at([m[0] + 9 * s[0], m[1] + 9 * s[1]])], INK, 1.5, [6, 6]);
      line(g, [at([0, 0]), at(h)], INK, 1.5, [6, 6]);
      dot(g, ...at(h), narrow ? 11 : 15, "rgba(255,207,63,.9)");
    }
    dot(g, f.x, f.y, 4, INK);
    k.forEach((q) => dot(g, ...q, narrow ? 7 : 9, GREEN, CARD, 2));
    o.P.map(at).forEach((q) => dot(g, ...q, narrow ? 3.5 : 5, GREEN));
    g.restore();
    const area = (l) => `area ${size(l) < 100 ? size(l).toFixed(1) : size(l) < 1e6 ? Math.round(size(l)) : "over a million"}`;
    return [`${many(K.length, "corner")}, ${area(K)}`, end ? `${many(K.length, "side")}, ${area(D)}` : "has no end", size(K), end ? size(D) : 30];
  },
  press: (o, q, b) => {
    const f = bodies.frame(b);
    const [d, i] = o.P.map(([x, y], j) => [Math.hypot(f.x + x * f.u - q[0], f.y - y * f.u - q[1]), j]).sort((x, y) => x[0] - y[0])[0];
    if (d > 40) return false;
    o.grip = i;
    o.held = true;
    return true;
  },
  move: (o, q, b) => {
    const f = bodies.frame(b);
    o.P = o.P.map((v, i) => (i === o.grip ? onGrid([clamp((q[0] - f.x) / f.u, -2.4, 2.4), clamp((f.y - q[1]) / f.u, -2.4, 2.4)]) : v));
  },
  hint: "Pull at a corner",
};

/** The six patterns, by the number of their hours; after half a turn each stands where its partner stood.
 *  The partner of a coil or of a field is not one of them, but a set of hours or of maps, and is drawn as such. */
const SIX = { 1: [0, -1.5], 2: [-0.62, -0.5], 3: [0.62, -0.5], 4: [-0.62, 0.5], 6: [0.62, 0.5], 12: [0, 1.5] };
const NEXT = [[1, 2], [1, 3], [2, 4], [2, 6], [3, 6], [4, 12], [6, 12]];
const NAMES = ["hours", "rounds", "elements"];
const six = {
  draw: ({ g, o, narrow }, b) => {
    const t = ease(o.over);
    const a = Math.PI * t;
    const u = Math.min(b.w / 2.1, b.h / 3.75);
    const [cx, cy] = [b.x + b.w / 2, b.y + b.h / 2];
    const at = (d) => {
      const [x, y] = SIX[d];
      return [cx + (x * Math.cos(a) - y * Math.sin(a)) * u, cy - (x * Math.sin(a) + y * Math.cos(a)) * u];
    };
    const colour = t < 0.5 ? GREEN : RED;
    NEXT.forEach(([p, q]) => line(g, [at(p), at(q)], INK, narrow ? 2 : 3));
    Object.keys(SIX).forEach((k) => {
      const d = t < 0.5 ? +k : 12 / k;
      const [x, y] = at(k);
      const r = u * 0.3;
      if (o.names === 0 || t >= 0.5) face(g, { x, y, r }, twelve.filter((h) => h % (12 / d) === 0), colour, t < 0.5 ? LIGHT : ROSE);
      else {
        dot(g, x, y, r * 1.2, CARD, colour, 2.5);
        if (o.names === 1) {
          line(g, [...Array(60 * d + 1).keys()].map((i) => {
            const [X, Y] = winding(d, (TAU * i) / 60);
            return [x + X * r * 0.72, y + Y * r * 0.72];
          }), colour, d > 4 ? 1 : 1.8);
        } else word(g, String(2 ** d), x, y + r * 0.2, r * 0.62, colour, 600);
      }
    });
    Object.keys(SIX).forEach((k) => {
      const [x, y] = at(k);
      if (o.names < 2 || t >= 0.5) word(g, String(t < 0.5 ? k : 12 / k), x + u * 0.5, y + u * 0.06, u * 0.17, colour, 600);
    });
    return ["above: large", "below: small", 1, 1];
  },
};

const PICTURES = [table, table, clocks, waves, coil, squares, zeros, worlds, bodies, six];
const regular = (n, r = 1.35, turn = 0.3) => [...Array(n).keys()].map((i) => [r * Math.cos((TAU * i) / n + turn), r * Math.sin((TAU * i) / n + turn)]);
const roots = (n) => regular(n, 1, 0);

export default {
  setup() {
    const o = this;
    Object.assign(o, { seat: 0, A: [4], strange: null, H: [4], F: [0, 3, 6, 9], glue: 3, k: 4, x: 1234, Z: roots(3), S: [0, 8], P: regular(5, 1.3).map(onGrid), grip: 0, over: 0, overTo: 0, names: 0 });
    let seed = 11;
    const chance = () => (seed = (seed * 48271) % 2147483647) / 2147483647;
    const other = () => {
      // The table has a pair of partners that is worth looking at, and the rest of it is thrown.
      o.strange = [...Array(144)].map(() => chance() < 0.5);
      const h = Math.floor(chance() * 12);
      for (const s of [3, 7]) for (let k = 0; k < 12; k++) if (o.strange[h * 12 + k] && chance() < 0.75) o.strange[((h + s) % 12) * 12 + k] = true;
      o.A = [h];
    };
    const act = {
      four: () => (o.A = [4]),
      six: () => (o.A = [4, 6]),
      clear: () => (o.A = []),
      back: () => (o.A = closed(table.rel(o), o.A, 12, 12)),
      other,
      hours: () => Object.assign(o, { strange: null, A: [4] }),
      turnover: () => (o.H = partner(clockRel, closed(clockRel, o.H, 12, 12), 12)),
      one: () => (o.F = [0]),
      comb: () => (o.F = [0, 3, 6, 9]),
      comb4: () => (o.F = [0, 4, 8]),
      any: () => {
        do o.F = twelve.filter(() => chance() < 0.4);
        while (!o.F.length);
      },
      all: () => (o.F = twelve),
      none: () => (o.Z = []),
      wet: () => (o.S = toggled(o.S, 0)),
      ifthen: () => (o.S = toggled(o.S, 8)),
      forget: () => (o.S = []),
      tri: () => (o.P = regular(3).map(onGrid)),
      quad: () => (o.P = regular(4, 1.35, 0).map(onGrid)),
      hex: () => (o.P = regular(6).map(onGrid)),
      many: () => (o.P = regular(24, 1.25).map(onGrid)),
      turn: () => (o.overTo = o.overTo ? 0 : 1),
      names: () => (o.names = (o.names + 1) % NAMES.length),
    };
    [1, 2, 3, 4, 6, 12].forEach((d) => {
      act[`d${d}`] = () => (o.glue = d);
      act[`k${d}`] = () => (o.k = d);
      act[`r${d}`] = () => (o.Z = roots(d));
    });
    o.el.addEventListener("click", (e) => act[e.target.closest?.("[data-do]")?.dataset.do]?.());
    const point = (e) => {
      const b = o.cv.getBoundingClientRect();
      return [e.clientX - b.left, e.clientY - b.top];
    };
    o.cv.addEventListener("pointerdown", (e) => {
      if (!o.area || !PICTURES[o.seat].press?.(o, point(e), o.area)) return;
      used[`reversed${o.seat}`] = true;
      if (!o.held) return;
      o.cv.setPointerCapture(e.pointerId);
      e.preventDefault();
    });
    o.cv.addEventListener("pointermove", (e) => {
      const q = point(e);
      if (o.held) return PICTURES[o.seat].move(o, q, o.area);
      const b = o.area;
      o.cv.style.cursor = b && PICTURES[o.seat].press && q[0] > b.x && q[0] < b.x + b.w && q[1] > b.y && q[1] < b.y + b.h ? "pointer" : "";
    });
    const end = () => (o.held = false);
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
    const last = PICTURES.length - 1;
    const seat = Math.min(last, Math.round(p));
    if (seat !== o.seat) Object.assign(o, { seat, held: false });
    if (seat === 0) o.strange = null;
    const slow = still ? 9 : dt / 1.6;
    o.over += clamp(o.overTo - o.over, -slow, slow);
    g.setTransform(o.d, 0, 0, o.d, 0, 0);
    g.clearRect(0, 0, o.w, o.h);
    const pic = PICTURES[seat];
    const foot = o.narrow ? 46 : 78;
    const head = o.narrow ? 16 : 26;
    const b = (o.area = { x: o.r.x, y: o.r.y + head - (o.narrow ? 10 : 0), w: o.r.w, h: o.r.h - foot - head });
    g.globalAlpha = clamp(1.35 - 2.7 * Math.abs(seat - Math.min(p, last)));
    const pen = { g, o, ms, dt, narrow: o.narrow };
    const words = pic.draw(pen, b);
    if (pic !== six) beam(pen, { x: o.r.x, y: b.y + b.h + (o.narrow ? 10 : 14), w: o.r.w, h: foot - 8 }, ...words);
    if (pic.hint) hint(g, `reversed${seat}`, pic.hint, o.r.x + o.r.w / 2, b.y - (o.narrow ? 5 : 10), 1, INK, `italic 500 ${o.narrow ? 13 : 17}px ${FACE}`);
  },
};
