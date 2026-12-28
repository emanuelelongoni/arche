// A printed square that can be read although it is damaged, and the rings behind it: a wheel of whole numbers, tables of products,
// curves through four points, numbers a + bi for a prime, the 256 rows of eight, and the search for the signs that are wrong.
import { clamp, ease, hint, mix, still, used } from "./engine.js";

const PAPER = "#D9F24F";
const INK = "#14140F";
const BLUE = "#3A1FC9";
const PINK = "#F0246E";
const MIST = "#B4CC2F";
const PALE = "#ECFA9C";
const FACE = "Atkinson, sans-serif";
const TAU = 2 * Math.PI;
const upto = (n) => Array.from({ length: n }, (_, i) => i);

// ── The field with 256 numbers ───────────────────────────────────────────────────────────────
/** The product of two rows of eight, where the polynomial `f` of degree eight is zero. */
export const times = (a, b, f) => {
  let s = 0;
  for (; b; b >>= 1) {
    if (b & 1) s ^= a;
    a <<= 1;
    if (a & 256) a ^= f;
  }
  return s;
};
export const OURS = 0b100011101;
const EXP = [1];
for (let i = 1; i < 510; i++) EXP.push(times(EXP[i - 1], 2, OURS));
const LOG = [];
upto(255).forEach((i) => (LOG[EXP[i]] = i));
const mul = (a, b) => (a && b ? EXP[LOG[a] + LOG[b]] : 0);
const div = (a, b) => (a ? EXP[LOG[a] + 255 - LOG[b]] : 0);

/** The parts of a polynomial with coefficients 0 and 1, by trying. */
export const parts = (f) => {
  const degree = (x) => 31 - Math.clz32(x);
  const found = [];
  for (let d = 2; degree(d) * 2 <= degree(f); d++)
    for (;;) {
      let [r, q] = [f, 0];
      while (r && degree(r) >= degree(d)) {
        q |= 1 << (degree(r) - degree(d));
        r ^= d << (degree(r) - degree(d));
      }
      if (r) break;
      found.push(d);
      f = q;
      if (degree(f) < degree(d)) break;
    }
  if (f > 1) found.push(f);
  return found;
};
/** The powers of x, until one comes back. If x is a part of the polynomial, 1 never does. */
export const powers = (f) => {
  const all = [1];
  for (let v = times(1, 2, f); v !== 1 && all.length < 256; v = times(v, 2, f)) all.push(v);
  return all.length < 256 ? all : null;
};

// ── The word and its law ─────────────────────────────────────────────────────────────────────
const SIGNS = 26;
const CHECKS = 17;
const LETTERS = "0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZ $%*+-./:";
const bits = (v, n) => upto(n).map((i) => (v >> (n - 1 - i)) & 1);
/** Nine signs for ten letters, after the rule for squares of this kind. */
export const message = (text) => {
  const b = [...bits(2, 4), ...bits(text.length, 9)];
  for (let i = 0; i < text.length; i += 2) {
    const [p, q] = [LETTERS.indexOf(text[i]), LETTERS.indexOf(text[i + 1])];
    b.push(...(i + 1 < text.length ? bits(45 * p + q, 11) : bits(p, 6)));
  }
  while (b.length < 72) b.push(0);
  return upto(9).map((i) => parseInt(b.slice(8 * i, 8 * i + 8).join(""), 2));
};
export const letters = (signs) => {
  const b = signs.slice(0, 9).flatMap((v) => bits(v, 8));
  const take = (from, n) => parseInt(b.slice(from, from + n).join(""), 2);
  if (take(0, 4) !== 2) return null;
  const n = take(4, 9);
  if (n > 10) return null;
  let text = "";
  for (let i = 0; i < n; i += 2) {
    // Two letters in eleven bits, and a last one that stands alone in six.
    const two = i + 1 < n;
    const v = take(13 + (i / 2) * 11, two ? 11 : 6);
    if (v >= (two ? 2025 : 45)) return null;
    text += (two ? LETTERS[Math.floor(v / 45)] : "") + LETTERS[v % 45];
  }
  return text;
};
const G = upto(CHECKS).reduce((g, i) => [...g, 0].map((v, k) => v ^ (k ? mul(g[k - 1], EXP[i]) : 0)), [1]);
/** The message, and the remainder that makes the whole zero where g is zero. The first sign is the highest coefficient. */
export const wordOf = (m) => {
  const r = [...m, ...Array(CHECKS).fill(0)];
  m.forEach((_, i) => {
    const q = r[i];
    G.forEach((v, k) => (r[i + k] ^= mul(q, v)));
  });
  return [...m, ...r.slice(m.length)];
};
const value = (c, at) => c.reduce((s, v) => mul(s, at) ^ v, 0);
export const values = (c) => upto(CHECKS).map((k) => value(c, EXP[k]));
/** Linear equations over the field, each row with its right side at the end. Null if there is no solution or more than one. */
const solve = (rows, n) => {
  const a = rows.map((r) => [...r]);
  for (let c = 0; c < n; c++) {
    const p = a.findIndex((r, i) => i >= c && r[c]);
    if (p < 0) return null;
    [a[c], a[p]] = [a[p], a[c]];
    const d = a[c][c];
    a[c] = a[c].map((v) => div(v, d));
    a.forEach((r, i) => {
      const q = r[c];
      if (i !== c && q) a[i] = r.map((v, k) => v ^ mul(q, a[c][k]));
    });
  }
  return a.slice(n).some((r) => r[n]) ? null : a.slice(0, n).map((r) => r[n]);
};
/** What is wrong with a word: the places and the errors, or null if no word is within eight signs. As the text tells it. */
export const search = (c) => {
  const s = values(c);
  if (s.every((v) => !v)) return { s, places: [], errors: [], word: c };
  for (let m = 1; m <= 8; m++) {
    const l = solve(upto(CHECKS - m).map((k) => [...upto(m).map((i) => s[k + i]), s[k + m]]), m);
    if (!l) continue;
    const places = upto(SIGNS).filter((j) => value([1, ...[...l].reverse()], EXP[SIGNS - 1 - j]) === 0);
    if (places.length !== m) continue;
    const errors = places.map((j) => {
      const b = EXP[SIGNS - 1 - j];
      const p = places.filter((q) => q !== j).reduce((u, q) => [...u, 0].map((v, k) => v ^ (k ? mul(u[k - 1], EXP[SIGNS - 1 - q]) : 0)), [1]);
      return div([...p].reverse().reduce((t, v, k) => t ^ mul(v, s[k]), 0), value(p, b));
    });
    const word = [...c];
    places.forEach((j, i) => (word[j] ^= errors[i]));
    if (values(word).some((v) => v)) continue;
    return { s, places, errors, word };
  }
  return { s, places: null, errors: null, word: null };
};

// ── The printed square, version 1 with the strongest correction ──────────────────────────────
const N = 21;
const MASK = 3;
/** Where the bits of the signs lie, in order. */
const PLACES = [];
const fixed = upto(N).map(() => Array(N).fill(null));
{
  for (const [r0, c0] of [[0, 0], [0, N - 7], [N - 7, 0]])
    for (let r = -1; r < 8; r++)
      for (let c = -1; c < 8; c++) {
        if (!fixed[r0 + r] || fixed[r0 + r][c0 + c] === undefined) continue;
        const far = Math.max(Math.abs(r - 3), Math.abs(c - 3));
        fixed[r0 + r][c0 + c] = +(far !== 2 && far < 4);
      }
  for (let i = 8; i < N - 8; i++) fixed[6][i] = fixed[i][6] = +(i % 2 === 0);
  // What kind of square it is, twice, with a code of its own.
  const kind = (2 << 3) | MASK;
  let rest = kind << 10;
  for (let i = 14; i >= 10; i--) if ((rest >> i) & 1) rest ^= 0x537 << (i - 10);
  const told = ((kind << 10) | rest) ^ 0x5412;
  const bit = (i) => (told >> i) & 1;
  for (let i = 0; i < 15; i++) {
    if (i < 8) fixed[8][N - 1 - i] = bit(i);
    else fixed[N - 15 + i][8] = bit(i);
    if (i < 6) fixed[i][8] = bit(i);
    else if (i < 8) fixed[i + 1][8] = bit(i);
    else if (i === 8) fixed[8][7] = bit(i);
    else fixed[8][14 - i] = bit(i);
  }
  fixed[N - 8][8] = 1;
  let up = true;
  for (let c = N - 1; c > 0; c -= 2) {
    if (c === 6) c--;
    for (const r of up ? upto(N).reverse() : upto(N)) for (const d of [0, 1]) if (fixed[r][c - d] === null) PLACES.push([r, c - d]);
    up = !up;
  }
}
const flipped = (r, c) => +((r + c) % 3 === 0);
const TEXT = "STILL HERE";
const WORD = wordOf(message(TEXT));
/** Which bit lies at a place, or -1. */
const which = upto(N).map(() => Array(N).fill(-1));
PLACES.forEach(([r, c], i) => (which[r][c] = i));
const dark = (word) => fixed.map((row, r) => row.map((v, c) => (v !== null ? v : ((word[which[r][c] >> 3] >> (7 - (which[r][c] % 8))) & 1) ^ flipped(r, c))));
const PRINT = dark(WORD);
/** What one reads where some places have been rubbed out and are light now. */
export const read = (gone) => {
  const c = Array(SIGNS).fill(0);
  PLACES.forEach(([r, q], i) => {
    const seen = gone[r][q] ? 0 : PRINT[r][q];
    c[i >> 3] |= (seen ^ flipped(r, q)) << (7 - (i % 8));
  });
  return c;
};

// ── The scene ────────────────────────────────────────────────────────────────────────────────
const gcd = (a, b) => (b ? gcd(b, a % b) : a);
const EMPTY = () => upto(N).map(() => Array(N).fill(0));

export default {
  setup() {
    const o = this;
    Object.assign(o, {
      gone: EMPTY(), mended: -1e9, zeros: [12], n: 12, was: 12, since: -1e9, table: 12, cell: null, by: 5, sorted: false, sortedAt: -1e9,
      heights: [0.4, -0.5, 0.7, 0.1], prime: 13, spot: null, f: OURS, inOrder: false, sign: null, held: null, k: 0, drops: [], seen: {},
    });
    o.look();
    const wheel = (...z) => () => o.declare(z);
    const table = (n) => () => Object.assign(o, { table: n, cell: null });
    const prime = (p) => () => Object.assign(o, { prime: p, spot: null });
    const eights = (f) => () => Object.assign(o, { f, inOrder: false, cell: null });
    const act = {
      eight: () => o.spoil(8),
      nine: () => o.spoil(9),
      mend: () => Object.assign(o, { mended: performance.now(), lost: o.gone, gone: EMPTY() }) && o.look(),
      twelve: wheel(12),
      seven: wheel(7),
      bare: wheel(30),
      tseven: table(7),
      teight: table(8),
      ttwelve: table(12),
      tthirteen: table(13),
      byfive: () => (o.by = 5),
      byseven: () => (o.by = 7),
      sort: () => Object.assign(o, { sorted: !o.sorted, sortedAt: performance.now() }),
      pfive: prime(5),
      pseven: prime(7),
      peleven: prime(11),
      pthirteen: prime(13),
      ptwentynine: prime(29),
      ours: eights(OURS),
      another: eights(0b100011011),
      breaks: eights(0b101000101),
      powers: () => (o.inOrder = !o.inOrder),
    };
    o.el.addEventListener("click", (e) => act[e.target.closest?.("[data-do]")?.dataset.do]?.());
    const at = (e) => {
      const r = o.cv.getBoundingClientRect();
      return [e.clientX - r.left, e.clientY - r.top];
    };
    o.cv.addEventListener("pointerdown", (e) => {
      o.held = o.grip?.(at(e)) ?? null;
      if (!o.held) return;
      used[`zero${o.k}`] = 1;
      o.cv.setPointerCapture(e.pointerId);
      e.preventDefault();
    });
    o.cv.addEventListener("pointermove", (e) => {
      if (o.held) return typeof o.held === "function" && o.held(at(e));
      o.cv.style.cursor = o.over?.(at(e)) ? "pointer" : "";
      return undefined;
    });
    for (const end of ["pointerup", "pointercancel"]) o.cv.addEventListener(end, () => (o.held = null));
    o.cv.addEventListener("touchstart", (e) => {
      if (o.held) e.preventDefault();
    }, { passive: false });
  },

  declare(zeros) {
    const n = zeros.reduce(gcd);
    Object.assign(this, { was: this.n, n, zeros, since: performance.now() });
  },
  /** The page reads the square anew. */
  look() {
    this.now = read(this.gone);
    this.found = search(this.now);
    this.wrong = upto(SIGNS).filter((j) => this.now[j] !== WORD[j]);
  },
  /** Rubs out whole signs until so many are wrong. */
  spoil(n) {
    this.gone = EMPTY();
    this.look();
    const order = upto(SIGNS).map((j) => [Math.random(), j]).sort((a, b) => a[0] - b[0]).map((x) => x[1]);
    for (const j of order) {
      if (this.wrong.length >= n) break;
      for (const [r, c] of PLACES.slice(8 * j, 8 * j + 8)) this.rub(r, c);
      this.look();
    }
    used.zero0 = used.zero7 = used.zero8 = 1;
  },
  rub(r, c) {
    if (which[r]?.[c] === undefined || which[r][c] < 0 || this.gone[r][c]) return;
    this.gone[r][c] = 1;
    if (PRINT[r][c] && !still) this.drops.push({ r, c, t: performance.now(), a: Math.random() * 6 });
  },

  draw(p) {
    const o = this;
    const g = o.cv.getContext("2d");
    const scale = o.cv.width / o.w;
    g.setTransform(scale, 0, 0, scale, 0, 0);
    g.fillStyle = PAPER;
    g.fillRect(0, 0, o.w, o.h);
    o.k = clamp(Math.round(p), 0, 8);
    if (o.k !== o.last) Object.assign(o, { last: o.k, held: null, grip: null, over: null });
    const small = o.narrow;
    const pen = { g, o, small, px: small ? 15 : 20, b: o.r, now: performance.now() };
    g.save();
    g.globalAlpha = clamp(1.6 - 2.6 * Math.abs(p - o.k));
    [opening, wheel, products, o.k === 3 && past(o, "curve") > 0 ? curves : pairs, plane, bytes, signs, seeking, closing][o.k](pen);
    g.restore();
  },
};

// ── Drawing ──────────────────────────────────────────────────────────────────────────────────
const past = (o, id) => {
  const e = (o.an[id] ??= o.el.querySelector(`[data-at=${id}]`));
  return innerHeight * (o.narrow ? 0.8 : 0.58) - e.getBoundingClientRect().top;
};
const word = (g, text, x, y, px, colour = INK, align = "center", weight = 700) => {
  g.font = `${weight} ${px}px ${FACE}`;
  g.textAlign = align;
  g.fillStyle = colour;
  g.fillText(text, x, y);
};
const box = (g, x, y, w, colour, h = w) => {
  g.fillStyle = colour;
  g.fillRect(x, y, w, h);
};

/** The square. `colour` says how a dark place looks; `ghost` how one that has been rubbed out. */
const square = ({ g, o, now }, x, y, w, colour = () => INK, ghost = null) => {
  const u = w / N;
  const back = still ? 1 : clamp((now - o.mended) / 900);
  for (let r = 0; r < N; r++)
    for (let c = 0; c < N; c++) {
      if (!PRINT[r][c]) continue;
      const j = which[r][c] >> 3;
      if (o.gone[r][c]) {
        if (ghost) box(g, x + c * u + u * 0.12, y + r * u + u * 0.12, u * 0.76, ghost(j));
        continue;
      }
      // What was mended comes back in pink and turns dark.
      const fresh = back < 1 && o.lost?.[r][c];
      const s = fresh ? ease(clamp(back * 2.4 - (r + c) / N / 2)) : 1;
      box(g, x + c * u + (u * (1 - s)) / 2, y + r * u + (u * (1 - s)) / 2, u * s + (s === 1 ? 0.6 : 0), fresh ? PINK : colour(j, r, c));
    }
  o.drops = o.drops.filter((d) => now - d.t < 600);
  for (const d of o.drops) {
    const t = (now - d.t) / 600;
    g.save();
    g.globalAlpha *= 1 - t;
    g.translate(x + (d.c + 0.5) * u + Math.cos(d.a) * 14 * t, y + (d.r + 0.5) * u + 60 * t * t);
    g.rotate((d.a - 3) * t);
    box(g, (-u / 2) * (1 - t * 0.6), (-u / 2) * (1 - t * 0.6), u * (1 - t * 0.6), INK);
    g.restore();
  }
  return u;
};
/** A finger rubs on the square. */
const rubbing = (o, x, y, u) => {
  const on = ([a, b]) => a > x - u && a < x + (N + 1) * u && b > y - u && b < y + (N + 1) * u;
  let last = null;
  const go = (q) => {
    const from = last ?? q;
    const n = Math.max(1, Math.ceil(Math.hypot(q[0] - from[0], q[1] - from[1]) / (u * 0.5)));
    for (let k = 1; k <= n; k++) {
      const [c, r] = [(mix(from[0], q[0], k / n) - x) / u, (mix(from[1], q[1], k / n) - y) / u];
      for (let i = Math.floor(r - 1); i <= r + 1; i++) for (let j = Math.floor(c - 1); j <= c + 1; j++) if (Math.hypot(i + 0.5 - r, j + 0.5 - c) < 0.95) o.rub(i, j);
    }
    last = q;
    o.look();
  };
  o.grip = (q) => {
    if (!on(q)) return null;
    last = null;
    go(q);
    return go;
  };
  o.over = on;
};
/** More than eight signs are wrong, and what is left lies within eight signs of a word that was never printed. The page cannot see that; we can. */
const misled = (o) => o.wrong.length > 8 && !!o.found.word;
const saying = ({ g, o, px }, x, y, wide) => {
  const n = o.wrong.length;
  const text = o.found.word ? letters(o.found.word) : null;
  word(g, text ?? "…", x, y, Math.min(px * 2.5, wide / 6.2), text && n < 9 ? INK : PINK);
  const told = n === 0 ? "26 signs, all as they were printed" : misled(o) ? `${n} of 26 signs are wrong, and this is a different word` : !text ? `${n} of 26 signs are wrong. That is too many` : `${n} of 26 signs ${n === 1 ? "is" : "are"} wrong, and the page still reads this`;
  word(g, told, x, y + px * 1.55, px * 0.92, n > 8 ? PINK : INK, "center", 400);
};
const placed = ({ b, small }, share) => {
  const w = Math.min(b.w * (small ? 0.86 : 0.92), b.h * share);
  return [b.x + (b.w - w) / 2, b.y + (small ? 8 : 0), w];
};

const opening = (pen) => {
  const { g, o, b, px } = pen;
  const [x, y, w] = placed(pen, 0.76);
  const u = square(pen, x, y, w);
  rubbing(o, x, y, u);
  saying(pen, b.x + b.w / 2, y + w + px * 3.1, b.w);
  if (o.k === 0) hint(g, "zero0", "Rub here", x + w * 0.62, y - px * 0.5, 1, BLUE, `700 ${px}px ${FACE}`);
};

/** The whole numbers on a wheel; the numbers on one spoke have become equal. */
const wheel = (pen) => {
  const { g, o, b, px, small, now } = pen;
  const t = still ? 1 : ease(clamp((now - o.since) / 1300));
  const n = 1 / mix(1 / o.was, 1 / o.n, t);
  const cx = b.x + b.w / 2;
  const cy = b.y + b.h * 0.44;
  const R = Math.min(b.w / 2, b.h * 0.44) - (small ? 8 : 10);
  const last = Math.max(o.zeros.reduce((a, z) => Math.max(a, z), 0), n * 4, 12);
  const [inner, step] = [R * 0.24, (R * 0.72) / (last / n)];
  const spoke = o.spoke === undefined ? null : ((o.spoke % o.n) + o.n) % o.n;
  g.strokeStyle = MIST;
  g.lineWidth = 1.5;
  g.beginPath();
  const fine = Math.ceil((last / n) * 90);
  for (let i = 0; i <= fine; i++) {
    const turns = (i / fine) * (last / n);
    const a = TAU * turns - Math.PI / 2;
    const r = inner + turns * step;
    g.lineTo(cx + r * Math.cos(a), cy + r * Math.sin(a));
  }
  g.stroke();
  const size = clamp(Math.min((TAU * inner * 1.9) / n, step * 0.82), small ? 12 : 15, small ? 28 : 42);
  const spots = [];
  for (let k = 0; k <= last; k++) {
    const a = (TAU * k) / n - Math.PI / 2;
    const r = inner + (k / n) * step;
    const [x, y] = [cx + r * Math.cos(a), cy + r * Math.sin(a)];
    const nil = k % o.n === 0;
    const same = spoke !== null && k % o.n === spoke;
    g.beginPath();
    g.arc(x, y, size / 2, 0, TAU);
    g.fillStyle = nil ? (o.zeros.includes(k) ? BLUE : INK) : same ? PINK : PALE;
    g.fill();
    word(g, `${k}`, x, y + size * 0.17, size * (k > 99 ? 0.42 : 0.5), nil || same ? "#fff" : INK);
    spots.push({ x, y, k });
  }
  const near = (q) => spots.map((s) => [Math.hypot(s.x - q[0], s.y - q[1]), s.k]).sort((u, v) => u[0] - v[0])[0];
  o.over = (q) => near(q)[0] < Math.max(size * 0.6, 14);
  o.grip = (q) => {
    const [d, k] = near(q);
    if (d > Math.max(size * 0.6, 14) || !k || k % o.n === 0) return null;
    o.declare([...o.zeros, k]);
    return true;
  };
  const y = b.y + b.h * 0.44 + R + px * 2.4;
  word(g, `${o.zeros.join(" = ")} = 0`, cx, y, px * 1.7, BLUE);
  const left = o.n === 1 ? "Then 1 = 0, and everything is zero" : o.zeros.length > 1 ? `Then ${o.n} = 0, and ${o.n} numbers are left` : `${o.n} numbers are left`;
  word(g, left, cx, y + px * 1.55, px, INK, "center", 400);
  hint(g, "zero1", "Press a number", cx, b.y - (small ? 8 : 12), 1, BLUE, `700 ${px}px ${FACE}`);
};

const products = (pen) => {
  const { g, o, b, px, small } = pen;
  const n = o.table;
  const w = Math.min(b.w, b.h * 0.8);
  const u = w / n;
  const [x, y] = [b.x + (b.w - w) / 2, b.y];
  const cell = o.cell;
  for (let i = 1; i < n; i++) {
    const lit = cell && (cell[0] === i || cell[1] === i);
    word(g, `${i}`, x + (i + 0.5) * u, y + u * 0.66, u * 0.4, lit ? BLUE : INK, "center", lit ? 700 : 400);
    word(g, `${i}`, x + u * 0.55, y + (i + 0.64) * u, u * 0.4, lit ? BLUE : INK, "center", lit ? 700 : 400);
    for (let j = 1; j < n; j++) {
      const v = (i * j) % n;
      box(g, x + j * u + 1, y + i * u + 1, u - 2, v === 0 ? INK : v === 1 ? BLUE : PALE);
      word(g, `${v}`, x + (j + 0.5) * u, y + (i + 0.65) * u, u * 0.42, v < 2 ? "#fff" : INK, "center", 400);
    }
  }
  if (cell) {
    g.strokeStyle = PINK;
    g.lineWidth = 4;
    g.strokeRect(x + cell[1] * u + 1, y + cell[0] * u + 1, u - 2, u - 2);
  }
  const at = (q) => [Math.floor((q[1] - y) / u), Math.floor((q[0] - x) / u)];
  const inside = ([i, j]) => i > 0 && j > 0 && i < n && j < n;
  o.over = (q) => inside(at(q));
  o.grip = (q) => {
    const c = at(q);
    if (!inside(c)) return null;
    o.cell = c;
    return (z) => inside(at(z)) && (o.cell = at(z));
  };
  const cx = b.x + b.w / 2;
  const line = y + w + px * 2.2;
  const count = upto(n * n).filter((v) => v % n && Math.floor(v / n) && ((v % n) * Math.floor(v / n)) % n === 0).length;
  if (cell) word(g, `${cell[0]} · ${cell[1]} = ${cell[0] * cell[1]}${cell[0] * cell[1] < n ? "" : ` = ${(cell[0] * cell[1]) % n}`}`, cx, line, px * 1.6);
  else word(g, `${n} = 0`, cx, line, px * 1.6);
  const free = upto(n).filter((i) => i && gcd(i, n) > 1);
  word(g, count ? `Rows without a 1: ${free.join(", ")}` : "There is a 1 in each row", cx, line + px * 1.5, px, INK, "center", 400);
  hint(g, "zero2", "Press a cell", cx, b.y - (small ? 6 : 10), 1, BLUE, `700 ${px}px ${FACE}`);
};

const SHADES = { 5: [INK, "#FFFFFF", BLUE, PINK, "#8FA31E"], 7: [INK, "#FFFFFF", BLUE, PINK, "#8FA31E", "#8C7BF0", "#FF9A3D"] };
const pairs = (pen) => {
  const { g, o, b, px, now } = pen;
  const w = Math.min(b.w, b.h * 0.8);
  const u = w / 35;
  const [x, y] = [b.x + (b.w - w) / 2, b.y];
  const t = still ? 1 : ease(clamp((now - o.sortedAt) / 1800));
  const s = o.sorted ? t : 1 - t;
  // Where each number stands: in its own order, or first by the remainder of 5 and then by that of 7.
  const spot = upto(35).map((k) => mix(k, (k % 5) * 7 + (k % 7), s));
  const colours = SHADES[o.by];
  box(g, x, y, w, PALE);
  for (let i = 0; i < 35; i++) for (let j = 0; j < 35; j++) box(g, x + spot[j] * u, y + spot[i] * u, u + 0.4, colours[(i * j) % o.by]);
  if (s > 0.99) {
    g.strokeStyle = PAPER;
    g.lineWidth = 3;
    g.beginPath();
    for (let k = 1; k < 5; k++) {
      g.moveTo(x + 7 * k * u, y);
      g.lineTo(x + 7 * k * u, y + w);
      g.moveTo(x, y + 7 * k * u);
      g.lineTo(x + w, y + 7 * k * u);
    }
    g.stroke();
  }
  const cx = b.x + b.w / 2;
  const line = y + w + px * 2.2;
  const each = Math.min(b.w / 8, px * 3);
  colours.forEach((c, i) => {
    const q = cx + (i - (colours.length - 1) / 2) * each;
    box(g, q - px * 0.95, line - px * 0.8, px * 0.9, c);
    word(g, `${i}`, q + px * 0.2, line, px, INK, "left");
  });
  word(g, `What each product leaves on division by ${o.by}`, cx, line + px * 1.6, px, INK, "center", 400);
  o.grip = null;
  o.over = null;
};

/** The polynomial of degree below four with the given values at 1, 2, 3, 4. */
export const through = (h, x) => h.reduce((s, v, i) => s + v * upto(4).reduce((q, j) => (j === i ? q : (q * (x - 1 - j)) / (i - j)), 1), 0);
const curves = (pen) => {
  const { g, o, b, px, now } = pen;
  const [w, h] = [b.w, b.h * 0.82];
  const X = (x) => b.x + ((x - 0.4) / 4.2) * w;
  const Y = (y) => b.y + h / 2 - (y * h) / 3.2;
  g.save();
  g.beginPath();
  g.rect(b.x, b.y, w, h);
  g.fillStyle = PALE;
  g.fill();
  g.clip();
  const draw = (c, colour, width) => {
    g.beginPath();
    for (let i = 0; i <= 160; i++) {
      const x = 0.4 + (4.2 * i) / 160;
      g.lineTo(X(x), Y(through(o.heights, x) + c * (x - 1) * (x - 2) * (x - 3) * (x - 4)));
    }
    g.strokeStyle = colour;
    g.lineWidth = width;
    g.stroke();
  };
  const sway = still ? 0 : Math.sin(now / 1700) * 0.09;
  for (let k = -5; k <= 5; k++) if (k) draw(k * 0.22 + sway, "#A9BF2B", 1.8);
  draw(0, INK, 4);
  g.restore();
  o.heights.forEach((v, i) => {
    g.beginPath();
    g.arc(X(i + 1), Y(v), px * 0.62, 0, TAU);
    g.fillStyle = PINK;
    g.fill();
    word(g, `${i + 1}`, X(i + 1), b.y + h + px * 1.3, px, INK, "center", 400);
  });
  const near = (q) => upto(4).map((i) => [Math.hypot(X(i + 1) - q[0], Y(o.heights[i]) - q[1]), i]).sort((a, c) => a[0] - c[0])[0];
  o.over = (q) => near(q)[0] < 34;
  o.grip = (q) => {
    const [d, i] = near(q);
    if (d > 34) return null;
    used.zerocurve = 1;
    return (z) => (o.heights[i] = clamp(((b.y + h / 2 - z[1]) * 3.2) / h, -1.45, 1.45));
  };
  word(g, "(x−1)(x−2)(x−3)(x−4) = 0", b.x + w / 2, b.y + h + px * 3.4, Math.min(px * 1.4, w / 15), BLUE);
  hint(g, "zerocurve", "Move the points", b.x + w / 2, b.y - 10, 1, BLUE, `700 ${px}px ${FACE}`);
};

/** The numbers a + bi for a prime p. Black are those with a² + b² = 0: they make nothing with a − bi. */
const plane = (pen) => {
  const { g, o, b, px } = pen;
  const p = o.prime;
  const m = (p - 1) / 2;
  const w = Math.min(b.w, b.h * 0.8);
  const u = w / p;
  const [cx, cy] = [b.x + b.w / 2, b.y + w / 2];
  const rest = (v) => ((v % p) + p) % p;
  const mid = (v) => (rest(v) > m ? rest(v) - p : rest(v));
  const xy = (a, c) => [cx + a * u, cy - c * u];
  const nil = (a, c) => rest(a * a + c * c) === 0;
  const pad = u > 24 ? 1.5 : 0.75;
  let sum = null;
  for (let a = -m; a <= m; a++)
    for (let c = -m; c <= m; c++) {
      const [x, y] = xy(a, c);
      const on = a * a + c * c === p;
      if (on && a > c && c > 0) sum = [a, c];
      box(g, x - u / 2 + pad, y - u / 2 + pad, u - 2 * pad, nil(a, c) ? (on ? BLUE : INK) : PALE);
      if (u > 34) word(g, name(a, c), x, y + u * 0.09, u * 0.24, nil(a, c) ? "#fff" : INK, "center", 400);
    }
  // The two lines through zero, wound round the square.
  const k = upto(p).find((v) => rest(v * v + 1) === 0);
  if (sum) {
    g.beginPath();
    g.arc(cx, cy, Math.sqrt(p) * u, 0, TAU);
    g.strokeStyle = BLUE;
    g.lineWidth = 3;
    g.stroke();
  }
  if (o.spot) {
    const [a, c] = o.spot;
    const zero = nil(a, c);
    let other = [a, mid(-c)];
    if (!zero) {
      const q = rest(a * a + c * c);
      const r = upto(p).find((v) => rest(v * q) === 1);
      other = [mid(a * r), mid(-c * r)];
    }
    g.lineWidth = 4;
    g.strokeStyle = PINK;
    for (const z of [o.spot, other]) {
      const [x, y] = xy(...z);
      g.strokeRect(x - u / 2, y - u / 2, u, u);
    }
    o.told = a || c ? `(${name(a, c)})(${name(...other)}) = ${zero ? 0 : 1}` : "0";
  } else o.told = null;
  const at = (q) => [Math.round((q[0] - cx) / u), Math.round((cy - q[1]) / u)];
  const inside = (z) => z.every((v) => Math.abs(v) <= m);
  o.over = (q) => inside(at(q));
  o.grip = (q) => {
    if (!inside(at(q))) return null;
    o.spot = at(q);
    return (z) => inside(at(z)) && (o.spot = at(z));
  };
  const line = b.y + w + px * 2.2;
  word(g, sum ? `${p} = ${sum[0]}² + ${sum[1]}²` : `${p} is no sum of two squares`, cx, line, px * (sum ? 1.7 : 1.35), BLUE);
  word(g, o.told ?? (k === undefined ? `One may divide by all but 0, and there are ${p * p} numbers` : `Where ${p} = 0, ${k}² = −1`), cx, line + px * 1.6, px, INK, "center", 400);
  hint(g, "zero4", "Press a number", cx, b.y - 10, 1, BLUE, `700 ${px}px ${FACE}`);
};
const name = (a, c) => {
  const s = (v) => `${v}`.replace("-", "−");
  if (!c) return s(a);
  const i = `${Math.abs(c) === 1 ? "" : Math.abs(c)}i`;
  return a ? `${s(a)}${c < 0 ? "−" : "+"}${i}` : `${c < 0 ? "−" : ""}${i}`;
};

const RAISED = "⁰¹²³⁴⁵⁶⁷⁸";
const written = (f) => upto(9).reverse().filter((i) => (f >> i) & 1).map((i) => (i === 0 ? "1" : i === 1 ? "x" : `x${RAISED[i]}`)).join(" + ");
/** The table of products of the 255 rows that are not zero, as a picture of one point for each. */
const print = (f, order) => {
  const cv = document.createElement("canvas");
  cv.width = cv.height = 255;
  const g = cv.getContext("2d");
  const d = g.createImageData(255, 255);
  const [low, high] = [[236, 250, 156], [58, 31, 201]];
  let nil = 0;
  for (let i = 0; i < 255; i++)
    for (let j = 0; j < 255; j++) {
      const v = times(order[i], order[j], f);
      nil += !v;
      const c = v ? low.map((l, k) => mix(l, high[k], v / 255)) : [20, 20, 15];
      d.data.set([...c, 255], 4 * (255 * i + j));
    }
  g.putImageData(d, 0, 0);
  return { cv, nil };
};
const bytes = (pen) => {
  const { g, o, b, px, small, now } = pen;
  const key = o.f + (o.inOrder ? "o" : "");
  if (o.key !== key) {
    const cycle = powers(o.f);
    const full = cycle?.length === 255;
    o.sheet = { ...(o.seen[key] ??= print(o.f, o.inOrder && full ? cycle : upto(255).map((i) => i + 1))), cycle, full, parts: parts(o.f) };
    Object.assign(o, { before: o.key ? o.shown : null, key, shown: null, turned: now });
    o.shown = o.sheet.cv;
  }
  const top = px * 2.6;
  const most = Math.min(b.w, b.h * 0.8 - top);
  // Whole pixels for each product, if that does not make the table much smaller.
  const whole = (Math.floor((most * o.d) / 255) * 255) / o.d;
  const sharp = whole > most * 0.7;
  const w = sharp ? whole : most;
  const [x, y] = [b.x + (b.w - w) / 2, b.y + top];
  const u = Math.min(w / 9, px * 2.2);
  const x0 = b.x + b.w / 2 - 4.5 * u;
  for (let i = 0; i < 9; i++) {
    const on = (o.f >> (8 - i)) & 1;
    box(g, x0 + i * u + 2, b.y - px * 0.4, u - 4, on ? INK : PALE);
    word(g, i === 8 ? "1" : i === 7 ? "x" : `x${RAISED[8 - i]}`, x0 + (i + 0.5) * u, b.y - px * 0.4 + u * 0.6, u * 0.42, on ? "#fff" : INK);
  }
  g.imageSmoothingEnabled = !sharp;
  if (o.before) g.drawImage(o.before, x, y, w, w);
  const t = still ? 1 : ease(clamp((now - o.turned) / 900));
  if (t > 0) g.drawImage(o.shown, 0, 0, 255, Math.max(1, 255 * t), x, y, w, w * t);
  const cx = b.x + b.w / 2;
  const line = y + w + px * 1.8;
  const { parts: q, full, cycle, nil } = o.sheet;
  const often = [...new Set(q)].map((v) => [v, q.filter((w) => w === v).length]);
  const told = q.length === 1 ? "No parts, and nothing black" : often.map(([v, n]) => `${v === 2 ? "x" : `(${written(v)})`}${n > 1 ? RAISED[n] : ""}`).join("");
  word(g, told, cx, line, Math.min(px * 1.25, (b.w * 1.9) / Math.max(12, told.length)), q.length === 1 ? BLUE : PINK);
  const order = full ? "The powers of x are all 255" : cycle ? `The powers of x are only ${cycle.length}` : "No power of x comes back to 1";
  word(g, o.inOrder || q.length === 1 ? order : `${nil.toLocaleString("en-GB")} products are zero`, cx, line + px * 1.5, px, INK, "center", 400);
  const at = (z) => (z[1] > b.y - px * 0.6 && z[1] < b.y - px * 0.4 + u ? Math.floor((z[0] - x0) / u) : -1);
  o.over = (z) => at(z) > 0 && at(z) < 9;
  o.grip = (z) => {
    const i = at(z);
    if (i < 1 || i > 8) return null;
    o.f ^= 1 << (8 - i);
    return true;
  };
  hint(g, "zero5", "Press these", cx, b.y - px * 0.9, 1, BLUE, `700 ${px * (small ? 0.9 : 1)}px ${FACE}`);
};

const signs = (pen) => {
  const { g, o, b, px, now } = pen;
  const [x, y, w] = placed(pen, 0.72);
  // Untouched, the signs light up one after another.
  const j = o.sign ?? (still ? 0 : Math.floor(now / 1100) % SIGNS);
  const kept = o.gone;
  o.gone = EMPTY();
  const u = square(pen, x, y, w, (i, r, c) => (which[r][c] < 0 ? "#A9BF2B" : i < 9 ? BLUE : INK));
  o.gone = kept;
  const mine = PLACES.slice(8 * j, 8 * j + 8);
  g.strokeStyle = PINK;
  g.lineWidth = Math.max(3, u * 0.16);
  // The outline of the eight places: every side with a place of the sign on one side only.
  g.beginPath();
  const has = new Set(mine.map(String));
  for (const [r, c] of mine)
    for (const [dr, dc, a, d] of [[-1, 0, [0, 0], [1, 0]], [1, 0, [0, 1], [1, 1]], [0, -1, [0, 0], [0, 1]], [0, 1, [1, 0], [1, 1]]])
      if (!has.has(`${r + dr},${c + dc}`)) {
        g.moveTo(x + (c + a[0]) * u, y + (r + a[1]) * u);
        g.lineTo(x + (c + d[0]) * u, y + (r + d[1]) * u);
      }
  g.lineCap = "square";
  g.stroke();
  const cx = b.x + b.w / 2;
  const line = y + w + px * 2;
  const s = px * 1.5;
  bits(WORD[j], 8).forEach((v, i) => {
    box(g, cx + (i - 4) * s + 1.5, line - s * 0.7, s - 3, v ? (j < 9 ? BLUE : INK) : PALE);
    word(g, `${v}`, cx + (i - 3.5) * s, line - s * 0.7 + s * 0.68, s * 0.55, v ? "#fff" : INK);
  });
  word(g, `Sign ${j + 1}, the coefficient of ${j === 25 ? "1" : j === 24 ? "x" : `x${[...String(25 - j)].map((c) => "⁰¹²³⁴⁵⁶⁷⁸⁹"[c]).join("")}`}`, cx, line + s * 1.25, px, INK, "center", 400);
  const at = (q) => {
    const [c, r] = [Math.floor((q[0] - x) / u), Math.floor((q[1] - y) / u)];
    return which[r]?.[c] >= 0 && which[r][c] >> 3 < SIGNS ? which[r][c] >> 3 : null;
  };
  o.over = (q) => at(q) !== null;
  o.grip = (q) => {
    if (at(q) === null) return null;
    o.sign = at(q);
    return (z) => at(z) !== null && (o.sign = at(z));
  };
  hint(g, "zero6", "Press a sign", cx, y - px * 0.5, 1, BLUE, `700 ${px}px ${FACE}`);
};

const seeking = (pen) => {
  const { g, o, b, px, small } = pen;
  const [x, y, w] = placed(pen, 0.62);
  const found = o.found.places;
  const u = square(pen, x, y, w, () => INK, (j) => (found?.includes(j) ? PINK : "#A9BF2B"));
  rubbing(o, x, y, u);
  const cx = b.x + b.w / 2;
  const row = (list, line, label, colour) => {
    const s = Math.min(b.w / list.length, px * 1.45);
    word(g, label, cx, line - s * 0.35, px * 0.88, INK, "center", 400);
    list.forEach((v, i) => box(g, cx + (i - list.length / 2) * s + 1, line, s - 2, colour(v, i)));
    return line + s;
  };
  let line = y + w + px * (small ? 1.9 : 2.2);
  const quiet = o.found.s.every((v) => !v);
  line = row(o.found.s, line, quiet ? "The values at 1, α, …, α¹⁶ are all zero" : "The values at 1, α, …, α¹⁶ are not all zero", (v) => (v ? INK : PALE));
  const n = found?.length;
  const told = !found ? "No word is within eight signs of this" : misled(o) ? `${o.wrong.length} are wrong, and the page is misled to these ${n}` : n ? `L is zero at ${n} ${n === 1 ? "place" : "places"}: ${n === 1 ? "this sign is" : "these signs are"} wrong` : "So no sign is wrong";
  line = row(upto(SIGNS), line + px * 1.7, told, (j) => (found?.includes(j) ? PINK : PALE));
  word(g, o.found.word ? letters(o.found.word) ?? "…" : "…", cx, line + px * 1.9, px * 1.5, found && !misled(o) ? INK : PINK);
  hint(g, "zero7", "Rub here", x + w * 0.62, y - px * 0.5, 1, BLUE, `700 ${px}px ${FACE}`);
};

const closing = (pen) => {
  const { g, o, b, px } = pen;
  const [x, y, w] = placed(pen, 0.66);
  const u = square(pen, x, y, w, () => INK, () => "#A9BF2B");
  rubbing(o, x, y, u);
  const cx = b.x + b.w / 2;
  const line = y + w + px * 2.1;
  const zero = o.found.s.every((v) => !v);
  ["2 = 0", "α⁸ + α⁴ + α³ + α² + 1 = 0"].forEach((t, i) => word(g, t, cx, line + i * px * 1.7, px * 1.25, BLUE));
  word(g, zero ? "g = 0, and then the square is 0" : "g = 0, and the square is not 0", cx, line + px * 3.4, px * 1.25, zero ? BLUE : PINK);
  word(g, zero && !misled(o) ? TEXT : misled(o) ? "Too much is gone, and the page is misled" : o.found.word ? `${o.wrong.length} wrong, and still: ${letters(o.found.word)}` : "Too much is gone", cx, line + px * 5.1, px, INK, "center", 400);
};
