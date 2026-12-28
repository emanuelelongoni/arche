// The subject of groups: the same 24 moves of four things, and what they have been let act on from 1771 to 2004.
// Everything in the picture is a set on which they act. A thing y of such a set lies at the place g·y, where g is all
// that has been done so far, so that one press moves everything at once.
import { clamp, ease, hint, mix, past, seg, still, used } from "./engine.js";

const BACK = "#F0CB6B";
const INK = "#17130C";
const RED = "#A3200F";
const ROOTS = [RED, "#1D4E89", "#FFF9E8", INK];
const FACE = "Bricolage, sans-serif";
const TAU = 2 * Math.PI;

// ── The group ────────────────────────────────────────────────────────────────────────────────
const every = (n) => (n ? every(n - 1).flatMap((w) => [...Array(n).keys()].map((i) => [...w.slice(0, i), n - 1, ...w.slice(i)])) : [[]]);
const times = (a, b) => b.map((i) => a[i]);
const sign = (h) => h.reduce((s, x, i) => h.slice(i + 1).reduce((t, y) => (y < x ? -t : t), s), 1);
/** The elements, in an order in which the cosets of each group in the chain lie side by side. */
const chained = (elements, chain) => {
  if (!chain.length) return elements;
  const [H, ...rest] = chain;
  const left = [...elements];
  const out = [];
  while (left.length) {
    const own = H.map((h) => times(left[0], h).join());
    out.push(...chained(left.filter((x) => own.includes(x.join())), rest));
    left.splice(0, left.length, ...left.filter((x) => !own.includes(x.join())));
  }
  return out;
};
const ALL = every(4).sort((a, b) => (a.join() < b.join() ? -1 : 1));
const EVEN = ALL.filter((h) => sign(h) > 0);
const FOUR = EVEN.filter((h) => h.every((x, i) => h[x] === i));
const TWO = [[0, 1, 2, 3], [1, 0, 3, 2]];
const G = chained(ALL, [EVEN, FOUR, TWO]);
const AT = new Map(G.map((h, i) => [h.join(), i]));
const index = (h) => AT.get(h.join());
const MOVES = { two: [1, 0, 2, 3], both: [1, 0, 3, 2], three: [1, 2, 0, 3], four: [1, 2, 3, 0] };
const KEYS = Object.keys(MOVES);
const TABLE = G.map((h) => G.map((k) => index(times(h, k))));

/** The three ways to pair four things, each named by the partner of the first. */
const pairing = (h) => {
  for (let j = 1; j < 4; j++) if ((h.indexOf(0) >> 1) === (h.indexOf(j) >> 1)) return j - 1;
  return 0;
};
const COLUMN = G.map(pairing);
const WITHIN = G.map((_, i) => COLUMN.slice(0, i).filter((c) => c === COLUMN[i]).length);
const PAIRS = [[0, 1], [2, 3], [0, 2], [1, 3], [0, 3], [1, 2]];
const onPair = (g, k) => PAIRS.findIndex((p) => p.includes(g[PAIRS[k][0]]) && p.includes(g[PAIRS[k][1]]));
const onBlock = (g, k) => onPair(g, 2 * k) >> 1;

const rgb = (c) => [1, 3, 5].map((i) => parseInt(c.slice(i, i + 2), 16));
const blend = (a, b, t) => `rgb(${rgb(a).map((x, i) => Math.round(mix(x, rgb(b)[i], t))).join()})`;
/** A colour for each element: one hue for each coset of the group of four, one shade for each within it. */
const SHADE = G.map((_, i) => blend([RED, "#D9642A", "#FFF9E8", "#4F8A83", "#1D4E89", INK][i >> 2], BACK, [0, 0.2, 0.38, 0.54][i % 4]));

// ── The four roots at the corners of a tetrahedron ───────────────────────────────────────────
const CORNERS = [[1, 1, 1], [1, -1, -1], [-1, 1, -1], [-1, -1, 1]];
const matrix = (g) => [0, 1, 2].map((r) => [0, 1, 2].map((c) => CORNERS.reduce((s, v, i) => s + CORNERS[g[i]][r] * v[c], 0) / 4));
const apply = (M, v) => M.map((r) => r[0] * v[0] + r[1] * v[1] + r[2] * v[2]);
const trace = (M) => M[0][0] + M[1][1] + M[2][2];
const cross = (a, b) => [a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0]];
const inner = (a, b) => a[0] * b[0] + a[1] * b[1] + a[2] * b[2];
/** A matrix as a turn about an axis, and for a reflection a passage through the plane across it. */
const spin = (g) => {
  const M = matrix(g);
  const d = sign(g);
  const best = [[1, 0.3, 0.1], [0.1, 1, 0.3], [0.3, 0.1, 1]]
    .map((v) => {
      let [w, s] = [v, [0, 0, 0]];
      for (let k = 0; k < 12; k++) {
        s = s.map((x, i) => x + d ** k * w[i]);
        w = apply(M, w);
      }
      return s;
    })
    .sort((a, b) => inner(b, b) - inner(a, a))[0];
  const l = Math.hypot(...best);
  const n = best.map((x) => x / l);
  const e = cross(n, Math.abs(n[0]) < 0.7 ? [1, 0, 0] : [0, 1, 0]);
  const f = apply(M, e);
  const angle = Math.atan2(inner(cross(e, f), n), inner(e, f) - inner(f, n) * inner(e, n));
  return { n, angle, d };
};
const spun = ({ n, angle, d }, t, v) => {
  const along = inner(n, v);
  const side = v.map((x, i) => x - along * n[i]);
  const up = cross(n, side);
  return v.map((_, i) => side[i] * Math.cos(angle * t) + up[i] * Math.sin(angle * t) + n[i] * along * mix(1, d, t));
};

// ── Words in two letters ─────────────────────────────────────────────────────────────────────
// The laws xx, yyy and n times xy. Their group moves the tiles of a ball (n = 4, 5), of a plane (6) or of a plane with more
// than one parallel (7). A point has three coordinates, and lies on x² + y² + z² = 1, on z = 1 or on z² - x² - y² = 1.
const UNIT = [[1, 0, 0], [0, 1, 0], [0, 0, 1]];
export const product = (a, b) => a.map((r) => [0, 1, 2].map((j) => r[0] * b[0][j] + r[1] * b[1][j] + r[2] * b[2][j]));
const round = (a) => [[Math.cos(a), -Math.sin(a), 0], [Math.sin(a), Math.cos(a), 0], [0, 0, 1]];
const shift = (bend, d) => {
  const [c, s] = bend > 0 ? [Math.cos(d), Math.sin(d)] : bend < 0 ? [Math.cosh(d), Math.sinh(d)] : [1, d];
  return [[c, 0, s], [0, 1, 0], [-bend * s, 0, c]];
};
/** The way back, for a move that keeps x² + y² + bend·z², or for bend 0 the lengths in the plane z = 1. */
export const back = (bend, m) => {
  const t = [0, 1, 2].map((i) => [0, 1, 2].map((j) => m[j][i]));
  if (bend) return t.map((r, i) => r.map((v, j) => v * (i === 2 ? bend : 1) * (j === 2 ? bend : 1)));
  const [a, b] = [m[0][2], m[1][2]];
  return [[t[0][0], t[0][1], -t[0][0] * a - t[0][1] * b], [t[1][0], t[1][1], -t[1][0] * a - t[1][1] * b], [0, 0, 1]];
};
// The same moves once more, without rounding: tables of whole numbers and of m = 4cos²(π/n), which solves an equation with whole
// coefficients. They are products of two of the three reflections s(e_j) = e_j - c[i][j]·e_i, where c[i][j]·c[j][i] is 0, 1 or m.
// Different moves have different tables (Tits), so whether a word does nothing is decided by them, and the pictures only draw it.
/** m to the power d, by the lower powers; d is the length. */
const POWER = { 4: [2], 5: [-1, 3], 6: [3], 7: [1, -6, 5] };
const exact = (n, of) => {
  const top = POWER[n].map(of);
  const d = top.length;
  const num = (...a) => Array.from({ length: d }, (_, i) => of(a[i] ?? 0));
  const m = d > 1 ? num(0, 1) : num(POWER[n][0]);
  const add = (a, b) => a.map((v, i) => v + b[i]);
  const mul = (a, b) => {
    const c = Array(2 * d - 1).fill(of(0));
    a.forEach((v, i) => b.forEach((w, j) => (c[i + j] += v * w)));
    for (let k = 2 * d - 2; k >= d; k--) top.forEach((w, i) => (c[k - d + i] += c[k] * w));
    return c.slice(0, d);
  };
  const times = (A, B) => A.map((r) => [0, 1, 2].map((j) => add(add(mul(r[0], B[0][j]), mul(r[1], B[1][j])), mul(r[2], B[2][j]))));
  const unit = [0, 1, 2].map((i) => [0, 1, 2].map((j) => num(i === j ? 1 : 0)));
  // The reflections 0 and 1 commute, 1 and 2 make a move of three, 0 and 2 a move of n.
  const c = [[num(2), num(0), num(-1)], [num(0), num(2), num(-1)], [m.map((v) => -v), num(-1), num(2)]];
  const flip = (i) => unit.map((r, k) => (k === i ? r.map((v, j) => add(v, c[i][j].map((w) => -w))) : r));
  return { times, unit, x: times(flip(0), flip(1)), y: times(flip(1), flip(2)) };
};
const REACH = { 4: 24, 5: 24, 6: 24, 7: 19 };
const tilings = {};
/** The tiles that at most REACH[n] letters reach, a letter being x, y or y backwards. One tile has the corners A, C, D; y turns about A, and x about the middle of CD. */
export const tiling = (n) =>
  (tilings[n] ??= (() => {
    const bend = Math.sign(6 - n);
    const sixty = Math.PI / 3;
    const arc = bend > 0 ? Math.acos : Math.acosh;
    const near = bend ? arc(Math.cos(Math.PI / n) / Math.sin(sixty)) : 0.5;
    const far = bend ? arc(1 / Math.tan(sixty) / Math.tan(Math.PI / n)) : 1;
    const part = (letter, t) => (letter === "y" ? round((t * TAU) / 3) : product(product(shift(bend, near), round(t * Math.PI)), shift(bend, -near)));
    const at = (d, a) => product(round(a), shift(bend, d)).map((r) => r[2]);
    const [x, y] = [part("x", 1), part("y", 1)];
    // So few letters make small whole numbers. Words can be of any length, and are made with numbers of any length.
    const own = exact(n, Number);
    const steps = [[x, own.x], [y, own.y], [product(y, y), own.times(own.y, own.y)]];
    const list = [{ m: UNIT, e: own.unit, far: 0 }];
    const seen = new Map([[String(own.unit), UNIT]]);
    for (const t of list) {
      if (t.far === REACH[n]) break;
      for (const [s, e] of steps) {
        const next = own.times(t.e, e);
        const k = String(next);
        if (seen.has(k)) continue;
        const m = product(t.m, s);
        seen.set(k, m);
        list.push({ m, e: next, far: t.far + 1 });
      }
    }
    return { bend, part, x, y, list, seen, long: exact(n, BigInt), corners: [at(0, 0), at(far, sixty), at(far, -sixty)], middle: at(near * 0.55, 0) };
  })());
/** One letter more: the exact table of the word, and the move that is drawn. Where a tile of the list is met, it is taken from there, so that errors of rounding do not add up. */
export const further = (n, { code, m }, letter) => {
  const T = tiling(n);
  const next = T.long.times(code ?? T.long.unit, T.long[letter]);
  return { code: next, m: T.seen.get(String(next)) ?? product(m, T[letter]) };
};
/** Whether a word does nothing, by its exact table. */
export const nothing = (n, code) => !code || String(code) === String(tiling(n).long.unit);
/** As moves of four things: x exchanges two, and x and then y moves all four round. */
export const LETTERS = { x: [1, 0, 2, 3], y: [2, 1, 3, 0] };
/** A shortest word for each of the four moves at the foot. */
export const WORDS = (() => {
  const found = new Map([[G[0].map((_, i) => i).join(), ""]]);
  for (const [h, w] of found)
    for (const [c, l] of Object.entries(LETTERS)) {
      const k = times(l, h.split(",").map(Number)).join();
      if (!found.has(k)) found.set(k, w + c);
    }
  return Object.fromEntries(KEYS.map((k) => [k, found.get(MOVES[k].join())]));
})();

// ── The plane over the three remainders ──────────────────────────────────────────────────────
/** Its points but zero, with the remainder 2 written as -1. The first and the fifth lie on one line through zero, and so on. */
const POINTS = [[1, 0], [1, 1], [0, 1], [-1, 1], [-1, 0], [-1, -1], [0, -1], [1, -1]];
const third = (v) => ((((v + 1) % 3) + 3) % 3) - 1;
const sent = ([a, b, c, d], [x, y]) => POINTS.findIndex(([u, v]) => u === third(a * x + b * y) && v === third(c * x + d * y));
/** For each move of the four lines a table that makes it, as the places to which it sends the eight points. */
export const TABLES = (() => {
  const all = new Map();
  for (let k = 0; k < 81; k++) {
    const m = [27, 9, 3, 1].map((q) => (Math.floor(k / q) % 3) - 1);
    if (!third(m[0] * m[3] - m[1] * m[2])) continue;
    const to = POINTS.map((v) => sent(m, v));
    const move = to.slice(0, 4).map((i) => i % 4).join();
    all.set(move, [...(all.get(move) ?? []), to]);
  }
  return all;
})();

// ── All groups with 24 elements ──────────────────────────────────────────────────────────────
/** A permutation of twelve things, written in circles. */
const circles = (text) => {
  const h = [...Array(12).keys()];
  for (const c of text.split(" ")) [...c].forEach((d, i) => (h[parseInt(d, 12)] = parseInt(c[(i + 1) % c.length], 12)));
  return h;
};
// Each by four moves. The first generates a group of two or three elements, and each further one makes it twice or three times as large.
// The eight things 0 to 7 are 1, i, j, k and their opposites where quaternions are used.
const [MINUS, I, J] = ["04 15 26 37", "0145 2367", "0246 1753"];
export const FIFTEEN = [
  ["04 15 26 37", "0246 1357", "01234567", "89a"],
  ["02 13", "0123", "45", "678"],
  ["01", "23", "45", "678"],
  ["456", "02 13", "0123", "13 45"],
  ["89a", MINUS, I, `${J} 89`],
  ["89a", "04 15 26 37", "0246 1357", "01234567 89"],
  ["02 13", "0123", "456", "45"],
  ["01 23", "02 13", "012", "01"],
  ["01", "23", "456", "45"],
  ["45", "678", "02 13", "0123 67"],
  ["456", "02 13", "0123", "13"],
  ["89a", MINUS, I, J],
  ["456", "02 13", "13", "0123 45"],
  [MINUS, I, J, "123 567"],
  ["45", "01 23", "02 13", "012"],
].map((moves) => {
  const by = moves.map(circles);
  let list = [circles("0")];
  for (const m of by) {
    const own = new Set(list.map(String));
    const next = [...list];
    for (let p = m; !own.has(String(p)); p = times(m, p)) next.push(...list.map((h) => times(p, h)));
    list = next;
  }
  const at = new Map(list.map((h, i) => [String(h), i]));
  return { by, list, at, table: list.map((h) => list.map((k) => at.get(String(times(h, k))))) };
});
/** The group of the page among them, with its elements as moves of four things. */
const OURS = 7;
Object.assign(FIFTEEN[OURS], { list: FIFTEEN[OURS].list.map((h) => h.slice(0, 4)) });
FIFTEEN[OURS].at = new Map(FIFTEEN[OURS].list.map((h, i) => [String(h), i]));

const YEARS = [1771, 1832, 1854, 1870, 1872, 1897, 1911, 1987, 1995, 2004];

export default {
  setup() {
    const o = this;
    Object.assign(o, { g: MOVES.two.map((_, i) => i), old: null, move: null, t0: 0, seen: 0, keys: [], waiting: [], auto: null, long: 850, last: MOVES.two.map((_, i) => i) });
    Object.assign(o, { n: 4, word: [], way: [UNIT], code: null, queue: [], step: null, rows: FIFTEEN.map((q) => [q.list[0], q.list[0]]) });
    o.old = o.g;
    o.make = (key, waited = false) => {
      const now = performance.now();
      // The four moves are words in the group of 24. In the other groups the same words would do something else, so they lead back.
      // This is settled when the move is pressed and not when its picture comes, for the reader may choose another group meanwhile.
      if (o.seen === 7 && !waited) {
        if (o.n !== 4) Object.assign(o, { n: 4, word: [], way: [UNIT], code: null, queue: [], step: null });
        o.queue.push(...WORDS[key]);
      }
      // Presses during a move are made after it, all of them and in their order, and faster the more there are.
      if (o.move) {
        o.waiting.push(key);
        return;
      }
      o.long = 850 / (1 + o.waiting.length);
      Object.assign(o, { old: o.g, g: times(MOVES[key], o.g), move: MOVES[key], last: MOVES[key], turn: spin(MOVES[key]), t0: now, key });
      const k = KEYS.indexOf(key);
      o.rows = o.rows.map(([, c], i) => [c, times(i === OURS ? MOVES[key] : FIFTEEN[i].by[k], c)]);
    };
    o.turn = spin(MOVES.three);
    o.el.addEventListener("click", (e) => {
      const b = e.target.closest?.("[data-do]");
      if (!b) return;
      const wish = b.dataset.do;
      const n = +/^n([4-7])$/.exec(wish)?.[1];
      // Whoever writes a word or chooses a group needs no move that shows what is acted on.
      if (n || ["x", "y", "clear"].includes(wish)) Object.assign(o, { auto: null, mine: true });
      if (wish === "x" || wish === "y") o.queue.push(wish);
      if (n || wish === "clear") Object.assign(o, { n: n || o.n, word: [], way: [UNIT], code: null, queue: [], step: null });
      if (!MOVES[wish]) return;
      used.groups = true;
      o.auto = null;
      o.make(wish);
    });
    const under = (e) => {
      const b = o.cv.getBoundingClientRect();
      const [x, y] = [e.clientX - b.left, e.clientY - b.top];
      return o.keys.find((k) => x > k.x && x < k.x + k.w && y > k.y && y < k.y + k.h)?.key;
    };
    o.cv.addEventListener("pointermove", (e) => {
      o.over = under(e);
      o.cv.style.cursor = o.over ? "pointer" : "";
    });
    o.cv.addEventListener("pointerleave", () => (o.over = null));
    o.cv.addEventListener("click", (e) => {
      const key = under(e);
      if (!key) return;
      used.groups = true;
      o.auto = null;
      o.make(key);
    });
  },

  draw(p) {
    const o = this;
    const g = o.cv.getContext("2d");
    const ms = performance.now();
    if (o.move && ms - o.t0 > o.long + 50) Object.assign(o, { old: o.g, move: null });
    if (!o.move && o.waiting.length) o.make(o.waiting.shift(), true);
    // Whenever a new picture has come up, one move shows what is acted on. After that it waits for the reader.
    const here = Math.round(p);
    if (here !== o.seen && Math.abs(p - here) < 0.06) {
      o.seen = here;
      o.auto = !still && here < 11 && (here !== 7 || !(o.mine || o.word.length || o.queue.length || o.step)) ? KEYS[here % 4] : null;
    }
    if (here !== o.seen) o.auto = null;
    // It comes after the moves of the reader.
    if (o.auto && !o.move) {
      const key = o.auto;
      o.auto = null;
      o.make(key);
    }
    if (!still && !used.groups && !o.move && (p < 0.05 || p > 11.6) && ms - o.t0 > 2200) o.make(KEYS[Math.floor(Math.random() * 4)]);
    const raw = o.move ? clamp((ms - o.t0) / o.long) : 1;
    const t = still ? 1 : ease(raw);
    const lift = Math.sin(Math.PI * t);

    g.setTransform(o.d, 0, 0, o.d, 0, 0);
    g.fillStyle = BACK;
    g.fillRect(0, 0, o.w, o.h);
    const bar = o.narrow ? 50 : 62;
    const { x, y, w, h } = o.r;
    const line = o.narrow ? 0 : 58;
    const box = { x, y: y + line, w, h: h - bar - line - 22 };
    // How much of each picture is there.
    const on = (a, b = a) => clamp(1 - 2.2 * Math.max(a - p, p - b, 0));
    const pen = { g, o, t, lift, p, narrow: o.narrow };
    const show = (alpha, f) => {
      if (alpha <= 0.01) return;
      g.save();
      g.globalAlpha = alpha;
      f();
      g.restore();
    };

    if (!o.narrow) show(Math.min(seg(p, 0.5, 1), 1 - seg(p, 9.1, 9.6)), () => timeline(pen, x, y, w));
    const large = Math.max(1 - seg(p, 0.1, 0.9), seg(p, 11.2, 11.9));
    show(large, () => roots(pen, square(box, 0.3), Math.min(box.w, box.h) * 0.105));

    // The 24 arrangements go from the three values to the pieces, and from there to the rows of the square.
    const apart = clamp(past(o, "apart") / 250);
    const five = seg(past(o, "five"), -10, 170);
    const back = seg(p, 2.45, 2.9);
    show(Math.min(seg(p, 0.45, 1), 1 - seg(p, 3.05, 3.45)), () => {
      const alpha = g.globalAlpha;
      show(alpha * on(1), () => values(pen, box));
      g.globalAlpha = alpha * (1 - five * (1 - back));
      arrangements(pen, box, seg(p, 1.1, 1.9), seg(p, 2.1, 2.9), apart);
    });
    show(five * (1 - seg(p, 2.05, 2.5)), () => sixty(pen, box));
    show(Math.min(seg(p, 2.5, 3), 1 - seg(p, 3.1, 3.6)), () => table(pen, box, true));
    show(on(4), () => blocks(pen, box, true));
    show(on(5), () => sylow(pen, box, true));
    show(on(6), () => {
      const sums = seg(past(o, "sums"), -90, 70);
      solid(pen, box, sums);
    });
    show(on(7), () => words(pen, box, ms));
    show(on(8), () => nine(pen, box, seg(past(o, "curve"), -90, 70)));
    show(on(9), () => fifteen(pen, box));
    show(on(10), () => wall(pen, box));
    show(on(11), () => around(pen, box, ms));

    // The four things themselves are always there, beside the four buttons.
    keys(pen, x, y + h - bar, w, bar, 1 - large);
    const free = p < 0.4 ? y + h - bar - 12 : 0;
    if (free) hint(g, "groups", "Press a move", x + w / 2, free, 1 - p * 2.5, INK, `600 ${o.narrow ? 14 : 16}px ${FACE}`);
  },
};

// ── The pieces of the picture ────────────────────────────────────────────────────────────────
const disc = (g, x, y, r, fill) => {
  g.beginPath();
  g.arc(x, y, r, 0, TAU);
  g.fillStyle = fill;
  g.fill();
};
const label = (g, text, x, y, size, colour = INK, weight = 400, align = "center") => {
  g.font = `${weight} ${size}px ${FACE}`;
  g.textAlign = align;
  g.textBaseline = "alphabetic";
  g.fillStyle = colour;
  g.fillText(text, x, y);
};
const lines = (g, points, close = false) => {
  g.beginPath();
  points.forEach((q, i) => (i ? g.lineTo(...q) : g.moveTo(...q)));
  if (close) g.closePath();
};
/** Four places at the corners of a square, in the order round it. */
const square = (b, part) => {
  const [cx, cy, a] = [b.x + b.w / 2, b.y + b.h / 2, Math.min(b.w, b.h) * part];
  return [[cx - a, cy - a], [cx + a, cy - a], [cx + a, cy + a], [cx - a, cy + a]];
};
/** From one place to another, a little to the side, so that two that change places pass each other. */
const travel = (a, b, t, bend = 0.22) => {
  const s = Math.sin(Math.PI * t) * bend;
  return [mix(a[0], b[0], t) + (b[1] - a[1]) * s, mix(a[1], b[1], t) - (b[0] - a[0]) * s];
};
/** Where a thing lies, if `act` says how the group moves the places. */
const where = ({ o, t }, act, y, places, bend) => travel(places[act(o.old, y)], places[act(o.g, y)], t, bend);
const root = (g, i) => g[i];

const roots = (pen, places, r) => {
  const { g } = pen;
  places.forEach(([x, y]) => {
    g.beginPath();
    g.arc(x, y, r * 1.22, 0, TAU);
    g.strokeStyle = INK;
    g.lineWidth = Math.max(1, r * 0.045);
    g.stroke();
  });
  ROOTS.forEach((c, i) => {
    const [x, y] = where(pen, root, i, places);
    disc(g, x, y, r * (1 + 0.08 * pen.lift), c);
  });
};

const timeline = ({ g, o, p }, x, y, w) => {
  const at = (year) => x + 18 + ((w - 36) * (year - 1771)) / 233;
  g.strokeStyle = INK;
  g.lineWidth = 1.5;
  lines(g, [[at(1771), y], [at(2004), y]]);
  g.stroke();
  YEARS.forEach((year) => disc(g, at(year), y, 3, INK));
  // The last section has two years: the second preface comes with its own paragraph.
  const late = clamp(p - 1, 0, 5) + (p > 5.9 ? seg(past(o, "later"), -90, 70) : 0);
  const k = p > 7 ? Math.min(9, p) : p > 6 ? mix(late, 7, p - 6) : late;
  const i = Math.floor(k);
  const now = mix(YEARS[i], YEARS[Math.min(9, i + 1)], ease(k - i));
  disc(g, at(now), y, 9, RED);
  label(g, String(Math.round(now)), clamp(at(now), x + 24, x + w - 24), y + 36, 24, RED, 600);
};

/** One arrangement: its four roots in a row. */
const strip = (g, h, x, y, s) => h.forEach((i, k) => disc(g, x + (k - 1.5) * s * 2.25 + (k > 1 ? 1 : -1) * s * 0.35, y, s, ROOTS[i]));

/** The three values of the expression, each as a head over its eight arrangements. */
const columns = (b) => [0, 1, 2].map((c) => b.x + (b.w * (2 * c + 1)) / 6);
const values = (pen, b) => {
  const { g } = pen;
  const X = columns(b);
  const s = Math.min(b.w / 34, b.h / 26);
  const places = X.map((x) => [x, b.y + b.h * 0.1]);
  for (let c = 0; c < 3; c++) {
    const [x, y] = where(pen, onBlock, c, places, 0.12);
    // The blocks and the columns are both named by the partner of the first root.
    const [[a, d], [e, f]] = [PAIRS[2 * c], PAIRS[2 * c + 1]];
    [[a, d, -1], [e, f, 1]].forEach(([i, j, side]) => {
      const m = x + side * s * 3;
      g.lineWidth = s * 0.5;
      g.strokeStyle = INK;
      lines(g, [[m - s, y], [m + s, y]]);
      g.stroke();
      disc(g, m - s, y, s, ROOTS[i]);
      disc(g, m + s, y, s, ROOTS[j]);
    });
    label(g, "+", x, y + s * 0.55, s * 1.9, INK, 600);
  }
};

/** The 24 arrangements: in three columns, then as pieces of pieces, then as the heads of the rows. */
const arrangements = (pen, b, toNest, toRows, apart) => {
  const { g } = pen;
  const X = columns(b);
  const cell = tableCell(b);
  const wide = b.w / b.h > 0.62;
  const place = (i) => {
    const one = [X[COLUMN[i]], b.y + b.h * (0.24 + 0.1 * WITHIN[i])];
    // Two halves, three parts in each, two in each of these, and two again. The gaps open one after another.
    const [half, third, pair, last] = [Math.floor(i / 12), Math.floor(i / 4) % 3, Math.floor(i / 2) % 2, i % 2];
    const open = (k) => ease(clamp(apart * 4 - k));
    const [gh, gt, gp, gl] = [0.1 * open(0), 0.045 * open(1), 0.022 * open(2), 0.012 * open(3)];
    const step = (1 - 0.045 * 2 - 0.022 * 3 - 0.012 * 6 - 0.04) / 12;
    const row = third * 4 + pair * 2 + last;
    const mid = row * step + third * gt + (third * 2 + pair) * (gp / 2) * 1.2 + (row / 2) * (gl / 2);
    const full = 11 * step + 2 * gt + 5 * (gp / 2) * 1.2 + 5.5 * (gl / 2);
    const two = [b.x + b.w * (0.5 + (half ? 1 : -1) * (0.13 + gh)), b.y + b.h * 0.5 + (mid - full / 2) * b.h];
    const three = [cell.x - (wide ? 26 : 13), cell.y + (i + 0.5) * cell.s];
    return [mix(mix(one[0], two[0], toNest), three[0], toRows), mix(mix(one[1], two[1], toNest), three[1], toRows)];
  };
  const places = G.map((_, i) => place(i));
  const s = mix(mix(Math.min(b.w / 40, b.h / 34), Math.min(b.w / 38, b.h / 40), toNest), Math.min(cell.s * 0.36, wide ? 4.6 : 2.2), toRows);
  // The frames of the pieces.
  if (toNest > 0.9 && toRows < 0.1) {
    g.save();
    g.globalAlpha *= seg(toNest, 0.9, 1) * (1 - 10 * toRows);
    [[12, 0, 26], [4, 1, 15], [2, 2, 6]].forEach(([n, k, pad]) => {
      const a = ease(clamp(apart * 4 - k));
      if (a < 0.02) return;
      g.strokeStyle = k ? INK : RED;
      g.lineWidth = k ? 1.2 : 3;
      for (let i = 0; i < 24; i += n) {
        const q = pad * Math.min(1, b.h / 520) + s;
        const [x, y] = places[i];
        const end = places[i + n - 1][1];
        g.save();
        g.globalAlpha *= a;
        g.beginPath();
        g.roundRect(x - s * 4.4 - q * 0.9, y - q, s * 8.8 + q * 1.8, end - y + 2 * q, 8);
        g.stroke();
        g.restore();
      }
    });
    g.restore();
  }
  G.forEach((h, i) => {
    const [x, y] = where(pen, (k, j) => index(times(k, G[j])), i, places, 0.1);
    strip(g, h, x, y, s);
  });
};

/** 120 moves of five letters: two halves, and no further. */
const FIVES = every(5);
const HALVES = [1, -1].map((s) => FIVES.filter((h) => sign(h) === s));
const sixty = ({ g }, b) => {
  const s = Math.min(b.w / 34, b.h / 32);
  HALVES.forEach((list, k) => {
    const cx = b.x + b.w * (k ? 0.76 : 0.24);
    const [dx, dy] = [s * 2.3, s * 2.3];
    list.forEach((_, i) => disc(g, cx + ((i % 6) - 2.5) * dx, b.y + b.h * 0.48 + (Math.floor(i / 6) - 4.5) * dy, s * 0.82, k ? "#1D4E89" : RED));
    g.strokeStyle = INK;
    g.lineWidth = 3;
    g.strokeRect(cx - dx * 3.3, b.y + b.h * 0.48 - dy * 5.3, dx * 6.6, dy * 10.6);
    label(g, "60", cx, b.y + b.h * 0.48 + dy * 5.3 + 30, 22, INK, 600);
  });
};

const tableCell = (b) => {
  const s = Math.min((b.w - (b.w > 420 ? 60 : 30)) / 24, b.h / 24);
  const extra = b.w > 420 ? 52 : 26;
  return { s, x: b.x + (b.w - 24 * s - extra) / 2 + extra, y: b.y + (b.h - 24 * s) / 2 };
};
const table = ({ g, o, t, lift }, b, beside) => {
  const c = beside ? tableCell(b) : { s: Math.min(b.w, b.h) / 24, x: b.x + (b.w - Math.min(b.w, b.h)) / 2, y: b.y + (b.h - Math.min(b.w, b.h)) / 2 };
  const rows = G.map((h, i) => [i, mix(index(times(o.old, h)), index(times(o.g, h)), t), index(times(o.g, h))]);
  // The rows that go up pass in front.
  rows.sort((p, q) => index(times(o.old, G[p[0]])) - p[2] - (index(times(o.old, G[q[0]])) - q[2]));
  const gap = c.s > 9 ? 1 : 0.35;
  rows.forEach(([i, y]) =>
    TABLE[i].forEach((k, j) => {
      g.fillStyle = SHADE[k];
      g.fillRect(c.x + j * c.s, c.y + y * c.s + (gap / 2) * (1 + 3 * lift), c.s + 0.4 - gap * 0.4, c.s - gap * (1 + 3 * lift));
    }),
  );
};

/** The six pairs of roots, in three blocks. */
const blocks = (pen, b) => {
  const { g, o, t } = pen;
  const u = Math.min(b.w / 3.3, b.h / 2.5);
  const at = [0, 1, 2].map((k) => [b.x + b.w / 2 + (k - 1) * u * 1.08, b.y + b.h / 2]);
  const inside = (k) => (k % 2 ? 1 : -1);
  for (let k = 0; k < 3; k++) {
    const [x, y] = where(pen, onBlock, k, at, 0.3);
    g.fillStyle = blend(BACK, INK, 0.1);
    g.strokeStyle = INK;
    g.lineWidth = 2.5;
    g.beginPath();
    g.roundRect(x - u * 0.46, y - u * 0.98, u * 0.92, u * 1.96, u * 0.14);
    g.fill();
    g.stroke();
  }
  PAIRS.forEach(([i, j], k) => {
    const [x, y] = where(pen, onBlock, k >> 1, at, 0.3);
    const [from, to] = [onPair(o.old, k), onPair(o.g, k)];
    const v = mix(inside(from), inside(to), t);
    const off = inside(from) === inside(to) ? 0 : Math.sin(Math.PI * t) * u * 0.18 * inside(from);
    const r = u * 0.27;
    const [cx, cy] = [x + off, y + v * u * 0.46];
    [[i, 0], [j, 1]].forEach(([c, side]) => {
      g.beginPath();
      g.arc(cx, cy, r, side ? -Math.PI / 4 : (3 * Math.PI) / 4, side ? (3 * Math.PI) / 4 : (7 * Math.PI) / 4);
      g.closePath();
      g.fillStyle = ROOTS[c];
      g.fill();
    });
  });
};

/** The subgroups: of size 8 as squares whose corners they turn, of size 3 as the turns about one root. */
const turned = (pen, k, places, r) => {
  const { g } = pen;
  const [x, y] = where(pen, root, k, places, 0.25);
  g.strokeStyle = INK;
  g.lineWidth = Math.max(1, r * 0.05);
  g.beginPath();
  g.arc(x, y, r * 0.74, 0, TAU);
  g.stroke();
  const others = [0, 1, 2, 3].filter((i) => i !== k);
  others.forEach((i, n) => {
    const a = (TAU * n) / 3 - Math.PI / 2;
    disc(g, x + r * 0.74 * Math.cos(a), y + r * 0.74 * Math.sin(a), r * 0.2, ROOTS[i]);
  });
  disc(g, x, y, r * 0.32, ROOTS[k]);
};
const eight = (pen, k, places, r) => {
  const { g } = pen;
  const [x, y] = where(pen, onBlock, k, places, 0.25);
  // The two pairs of the value are the diagonals: the eight moves that keep them are those of the square.
  const [[a, c], [d, e]] = [PAIRS[2 * k], PAIRS[2 * k + 1]];
  const q = [[a, -1, -1], [d, 1, -1], [c, 1, 1], [e, -1, 1]].map(([i, dx, dy]) => [i, x + dx * r * 0.62, y + dy * r * 0.62]);
  g.strokeStyle = INK;
  g.lineWidth = Math.max(1, r * 0.05);
  lines(g, q.map((v) => v.slice(1)), true);
  g.stroke();
  lines(g, [q[0].slice(1), q[2].slice(1)]);
  g.stroke();
  lines(g, [q[1].slice(1), q[3].slice(1)]);
  g.stroke();
  q.forEach(([i, u, v]) => disc(g, u, v, r * 0.22, ROOTS[i]));
};
const sylow = (pen, b) => {
  const { g } = pen;
  const r = Math.min(b.w / 9, b.h / 5.2);
  const top = [0, 1, 2].map((k) => [b.x + b.w / 2 + (k - 1) * r * 2.6, b.y + b.h * 0.24]);
  const low = [0, 1, 2, 3].map((k) => [b.x + b.w / 2 + (k - 1.5) * r * 2.2, b.y + b.h * 0.73]);
  for (let k = 0; k < 3; k++) eight(pen, k, top, r);
  for (let k = 0; k < 4; k++) turned(pen, k, low, r);
  const s = pen.narrow ? 13 : 17;
  label(g, "3 = 1 + 2 subgroups of size 8", b.x + b.w / 2, b.y + b.h * 0.24 + r * 1.35, s);
  label(g, "4 = 1 + 3 subgroups of size 3", b.x + b.w / 2, b.y + b.h * 0.73 + r * 1.5, s);
};

/** The tetrahedron, turned or reflected by the last move, its matrix, and all the sums. */
const tetra = (pen, cx, cy, r) => {
  const { g, o, t } = pen;
  const a = 0.5 + 0.1 * Math.sin(performance.now() / 2600) * (still ? 0 : 1);
  const view = ([x, y, z]) => {
    const [u, v] = [x * Math.cos(a) - z * Math.sin(a), x * Math.sin(a) + z * Math.cos(a)];
    const [m, n] = [y * Math.cos(0.42) - v * Math.sin(0.42), y * Math.sin(0.42) + v * Math.cos(0.42)];
    const s = (r * 0.62 * 7) / (7 - n);
    return [cx + u * s, cy - m * s, n];
  };
  const P = CORNERS.map((_, i) => view(o.move ? spun(o.turn, t, CORNERS[o.old[i]]) : CORNERS[o.g[i]]));
  const edges = PAIRS.map(([i, j]) => [i, j, P[i][2] + P[j][2]]).sort((p, q) => p[2] - q[2]);
  edges.forEach(([i, j]) => {
    lines(g, [P[i].slice(0, 2), P[j].slice(0, 2)]);
    g.strokeStyle = BACK;
    g.lineWidth = r * 0.075;
    g.stroke();
    g.strokeStyle = INK;
    g.lineWidth = r * 0.03;
    g.stroke();
  });
  [0, 1, 2, 3].sort((i, j) => P[i][2] - P[j][2]).forEach((i) => disc(g, P[i][0], P[i][1], r * (0.13 + 0.022 * P[i][2]), ROOTS[i]));
};
const COUNTS = [[3, 1], [1, 6], [0, 8], [-1, 9]];
const solid = (pen, b, sums) => {
  const { g, o } = pen;
  const small = pen.narrow;
  const M = matrix(o.last);
  const r = Math.min(b.w * 0.27, b.h * 0.3);
  tetra(pen, b.x + b.w * 0.3, b.y + b.h * 0.3, r);
  const s = Math.min(b.w * 0.115, b.h * 0.13, 62);
  const [mx, my] = [b.x + b.w * 0.77, b.y + b.h * 0.29];
  M.forEach((row, i) =>
    row.forEach((v, j) => {
      const [x, y] = [mx + (j - 1) * s, my + (i - 1) * s];
      if (i === j) {
        g.fillStyle = RED;
        g.fillRect(x - s * 0.46, y - s * 0.46, s * 0.92, s * 0.92);
      }
      label(g, String(v).replace("-", "−"), x, y + s * 0.2, s * 0.56, i === j ? "#FFF9E8" : INK, 600);
    }),
  );
  g.strokeStyle = INK;
  g.lineWidth = 2;
  [-1, 1].forEach((k) => {
    lines(g, [[mx + k * s * 1.5, my - s * 1.6], [mx + k * s * 1.7, my - s * 1.6], [mx + k * s * 1.7, my + s * 1.6], [mx + k * s * 1.5, my + s * 1.6]]);
    g.stroke();
  });
  label(g, o.last.every((x, i) => x === i) ? "nothing moved yet" : "the last move", mx, my - s * 1.6 - (small ? 10 : 18), small ? 13 : 17, INK, 400);
  label(g, `sum ${String(trace(M)).replace("-", "−")}`, mx, my + s * 1.6 + (small ? 20 : 34), small ? 15 : 21, RED, 600);
  if (sums < 0.01) return;
  // The square of each sum, as so many small squares: 9 + 6 + 0 + 9.
  g.save();
  g.globalAlpha *= sums;
  const u = Math.min(b.w / 21, b.h * 0.058);
  const top = b.y + b.h * 0.7;
  const mine = trace(M);
  let x = b.x + b.w / 2 - u * 10;
  COUNTS.forEach(([sum, n]) => {
    const wide = sum === 3 ? 3 : sum === 1 ? 2 : sum ? 3 : 4;
    const count = sum === 3 ? 9 : n;
    for (let i = 0; i < count; i++) {
      const [cx, cy] = [x + ((i % wide) + 0.5) * u, top + (Math.floor(i / wide) + 0.5) * u];
      if (!sum) {
        disc(g, cx, cy, u * 0.12, INK);
        continue;
      }
      g.fillStyle = sum === mine ? RED : INK;
      const gap = sum === 3 ? 0.02 : 0.09;
      g.fillRect(cx - u * (0.5 - gap), cy - u * (0.5 - gap), u * (1 - 2 * gap), u * (1 - 2 * gap));
    }
    const m = x + (wide * u) / 2;
    const f = small ? 12 : 16;
    label(g, `${n} × ${String(sum).replace("-", "−")}`, m, top - 9, f, sum === mine ? RED : INK, 600);
    label(g, String(sum * sum * n), m, top + 3 * u + f + 6, f + 4, sum === mine ? RED : INK, 600);
    x += (wide + 2.66) * u;
  });
  g.restore();
};

/** The tiles of the group of words, seen from the one where the word has led. */
const words = (pen, b, ms) => {
  const { g, o } = pen;
  const { bend, part, list, corners, middle } = tiling(o.n);
  // One letter after another, and faster the more are waiting.
  if (!o.step && o.queue.length) o.step = { letter: o.queue.shift(), t0: ms, long: still ? 1 : 620 / (1 + o.queue.length * 0.4) };
  let s = o.step ? ease(clamp((ms - o.step.t0) / o.step.long)) : 0;
  if (s === 1) {
    o.word.push(o.step.letter);
    const { code, m } = further(o.n, { code: o.code, m: o.way.at(-1) }, o.step.letter);
    o.way.push(m);
    Object.assign(o, { code, step: null });
    s = 0;
  }
  const small = pen.narrow;
  const f = small ? 14 : 18;
  const R = Math.min(b.w / 2, (b.h - f * 4.6) / 2);
  const [cx, cy] = [b.x + b.w / 2, b.y + R + 2];
  // The world moves the other way, so that the reader stays in the middle.
  const move = s ? back(bend, part(o.step.letter, s)) : UNIT;
  const lean = bend > 0 ? [[1, 0, 0], [0, Math.cos(0.5), -Math.sin(0.5)], [0, Math.sin(0.5), Math.cos(0.5)]] : UNIT;
  const view = product(lean, move);
  const zoom = o.n === 6 ? R * mix(0.2, 0.085, seg(past(o, "afar"), -60, 160)) : R;
  const flat = (v) => (bend < 0 ? [cx + (R * v[0]) / (1 + v[2]), cy - (R * v[1]) / (1 + v[2])] : [cx + zoom * v[0], cy - zoom * v[1]]);
  const outline = (P) =>
    P.flatMap((u, i) => {
      if (!bend) return [flat(u)];
      const v = P[(i + 1) % 3];
      const parts = bend > 0 ? 6 : u[2] > 6 ? 1 : 4;
      return Array.from({ length: parts }, (_, j) => {
        const q = u.map((k, l) => mix(k, v[l], j / parts));
        const l = Math.sqrt(Math.abs(q[0] ** 2 + q[1] ** 2 + bend * q[2] ** 2));
        // What lies behind the ball is pushed to its rim.
        const rim = bend > 0 && q[2] < 0 ? Math.hypot(q[0], q[1]) : l;
        return flat(q.map((k) => k / rim));
      });
    });
  g.save();
  disc(g, cx, cy, R, blend(BACK, INK, 0.16));
  g.clip();
  const start = product(view, back(bend, o.way.at(-1)));
  const tile = (m, fill, line) => {
    const P = corners.map((v) => apply(m, v));
    lines(g, outline(P), true);
    g.fillStyle = fill;
    g.fill();
    if (!line) return;
    g.strokeStyle = BACK;
    g.lineWidth = line;
    g.stroke();
  };
  const centre = (m) => apply(m, middle);
  const thick = small ? 1 : 1.5;
  const drawn = list.map(({ m }) => {
    const v = product(view, m);
    return [v, centre(v)];
  });
  const way = o.way.slice(-80).map((m) => centre(product(start, m)));
  const trail = (front) => {
    g.strokeStyle = RED;
    g.lineWidth = small ? 2 : 3;
    way.forEach((v, i) => {
      if (!i || (bend > 0 && v[2] + way[i - 1][2] > 0 !== front)) return;
      lines(g, [flat(way[i - 1]), flat(v)]);
      g.stroke();
    });
  };
  if (bend > 0) {
    const seen = (v) => corners.some((q) => apply(v, q)[2] > 0);
    drawn.filter(([v]) => seen(v)).forEach(([v, c]) => tile(v, blend("#1D4E89", "#FFF9E8", clamp(c[2]) ** 2), thick));
    if (seen(start)) tile(start, RED, thick);
    // The way behind the ball shines through.
    g.save();
    g.globalAlpha *= 0.3;
    trail(false);
    g.restore();
  } else {
    const size = o.n === 6 ? R / zoom : 1;
    drawn.forEach(([v, c]) => {
      const d = bend ? (c[2] - 1) / (c[2] + 1) : (c[0] ** 2 + c[1] ** 2) / size ** 2;
      if (d > 1.1) return;
      tile(v, blend("#FFF9E8", "#1D4E89", clamp(Math.sqrt(d) * 1.05)), bend && c[2] > 9 ? 0 : thick * (bend ? clamp(2 / c[2], 0.25, 1) : clamp(zoom / 40, 0.4, 1)));
    });
    if (Number.isFinite(start[0][0])) tile(start, RED, 0);
  }
  trail(true);
  const me = flat(centre(lean));
  disc(g, ...me, Math.max(4, Math.min(R * 0.035, zoom * 0.14)), INK);
  g.restore();
  const word = o.word.join("");
  const over = word && nothing(o.n, o.code);
  const most = small ? 18 : 26;
  label(g, word ? (word.length > most ? "…" : "") + word.slice(-most) : "the empty word", b.x + b.w / 2, cy + R + f * 1.9, f * 1.5, over ? RED : INK, 600);
  const reached = list.length;
  const count = { 4: "24 tiles, and no more", 5: "60 tiles, and no more", 6: `${reached} tiles within 24 letters`, 7: "4,616 tiles within 24 letters" }[o.n];
  label(g, over ? "This word does nothing. You are back." : count, b.x + b.w / 2, cy + R + f * 3.5, f, over ? RED : INK, over ? 600 : 400);
};

/** The plane of nine points and its four lines, and a curve on which these nine lie. */
const nine = (pen, b, more) => {
  const { g, o, t } = pen;
  const small = pen.narrow;
  const top = mix(b.h, b.h * 0.56, more);
  const u = Math.min(b.w, top) * 0.36;
  const [cx, cy] = [b.x + b.w / 2, b.y + top / 2];
  const at = (v) => [cx + u * v[0], cy - u * v[1]];
  const [from, to] = [o.old, o.g].map((h) => TABLES.get(h.join())[0]);
  const places = POINTS.map(at);
  const now = POINTS.map((_, i) => travel(places[from[i]], places[to[i]], t, 0.16));
  for (let k = 0; k < 4; k++) {
    const [p, q] = [now[k], now[k + 4]];
    const [dx, dy] = [(p[0] - q[0]) * 0.13, (p[1] - q[1]) * 0.13];
    lines(g, [[p[0] + dx, p[1] + dy], [q[0] - dx, q[1] - dy]]);
    g.strokeStyle = INK;
    g.lineWidth = u * 0.075;
    g.stroke();
    g.strokeStyle = ROOTS[k];
    g.lineWidth = u * 0.05;
    g.stroke();
  }
  now.forEach(([x, y], i) => {
    disc(g, x, y, u * 0.125, INK);
    disc(g, x, y, u * 0.1, ROOTS[i % 4]);
  });
  disc(g, cx, cy, u * 0.13, INK);
  label(g, "0", cx, cy + u * 0.055, u * 0.16, BACK, 600);
  if (more < 0.01) return;
  // The curve y² = x³ - x + 1. Its two real points of order three are those where it bends neither way.
  g.save();
  g.globalAlpha *= more;
  const h = b.h * 0.4;
  const [ox, oy, s] = [b.x + b.w * 0.44, b.y + b.h * 0.6 + h / 2, Math.min(h / 5.4, b.w / 6.4)];
  const put = (x, y) => [ox + s * x, oy - s * y];
  const height = (x) => Math.sqrt(Math.max(0, x ** 3 - x + 1));
  const left = -1.3247179572;
  const xs = Array.from({ length: 90 }, (_, i) => left + 3.55 * (i / 89) ** 2);
  g.beginPath();
  g.rect(b.x, oy - h / 2, b.w, h);
  g.clip();
  const X = INFLEXION;
  const Y = height(X);
  const slope = (3 * X * X - 1) / (2 * Y);
  g.setLineDash([6, 6]);
  for (const side of [1, -1]) {
    lines(g, [put(X - 2.6, side * (Y - 2.6 * slope)), put(X + 2.6, side * (Y + 2.6 * slope))]);
    g.strokeStyle = INK;
    g.lineWidth = 1.2;
    g.stroke();
  }
  g.setLineDash([]);
  lines(g, [...xs.toReversed().map((x) => put(x, height(x))), ...xs.map((x) => put(x, -height(x)))]);
  g.lineWidth = small ? 2.5 : 3.5;
  g.stroke();
  for (const side of [1, -1]) {
    disc(g, ...put(X, side * Y), small ? 7 : 10, INK);
    disc(g, ...put(X, side * Y), small ? 5 : 7.5, ROOTS[0]);
  }
  label(g, "y² = x³ − x + 1", b.x + b.w * 0.97, oy + h / 2 - 10, small ? 13 : 17, INK, 400, "right");
  g.restore();
};
/** The root between 0 and 1 of 3x⁴ - 6x² + 12x - 1. */
export const INFLEXION = (() => {
  let x = 0.1;
  for (let i = 0; i < 20; i++) x -= (3 * x ** 4 - 6 * x * x + 12 * x - 1) / (12 * x ** 3 - 12 * x + 12);
  return x;
})();

/** The squares of all groups with 24 elements. A press moves the rows of each by one of its own elements. */
const fifteen = (pen, b) => {
  const { g, o, t } = pen;
  const tall = b.h > b.w * 1.1;
  const [C, R] = tall ? [3, 5] : [5, 3];
  const gap = pen.narrow ? 9 : 16;
  const s = Math.min((b.w - gap * (C - 1)) / C, (b.h - gap * (R - 1)) / R);
  const [x0, y0] = [b.x + (b.w - C * s - (C - 1) * gap) / 2, b.y + (b.h - R * s - (R - 1) * gap) / 2];
  const smooth = g.imageSmoothingEnabled;
  g.imageSmoothingEnabled = false;
  FIFTEEN.forEach((q, i) => {
    q.picture ??= (() => {
      const c = document.createElement("canvas");
      c.width = c.height = 24;
      const d = c.getContext("2d");
      q.table.forEach((row, y) => row.forEach((k, x) => ((d.fillStyle = SHADE[k]), d.fillRect(x, y, 1, 1))));
      return c;
    })();
    const [x, y] = [x0 + (i % C) * (s + gap), y0 + Math.floor(i / C) * (s + gap)];
    const [old, now] = o.rows[i];
    const cell = s / 24;
    q.list.forEach((h, k) => {
      const at = mix(q.at.get(String(times(old, h))), q.at.get(String(times(now, h))), t);
      g.drawImage(q.picture, 0, k, 24, 1, x, y + at * cell, s, cell + 0.5);
    });
    g.strokeStyle = i === OURS ? RED : INK;
    g.lineWidth = i === OURS ? 5 : 1;
    const out = i === OURS ? 4 : 0;
    g.strokeRect(x - out, y - out, s + 2 * out, s + 2 * out);
  });
  g.imageSmoothingEnabled = smooth;
};

/** Everything at once. */
const wall = (pen, b) => {
  const { g } = pen;
  const tall = b.h > b.w * 1.15;
  const [C, R] = tall ? [2, 3] : [3, 2];
  const gap = pen.narrow ? 8 : 16;
  const [w, h] = [(b.w - gap * (C - 1)) / C, (b.h - gap * (R - 1)) / R];
  const cell = (i, pad = 0.1) => {
    const m = Math.min(w, h) * pad;
    return { x: b.x + (i % C) * (w + gap) + m, y: b.y + Math.floor(i / C) * (h + gap) + m, w: w - 2 * m, h: h - 2 * m };
  };
  for (let i = 0; i < 6; i++) {
    const c = cell(i, 0);
    g.fillStyle = blend(BACK, "#FFF9E8", 0.35);
    g.beginPath();
    g.roundRect(c.x, c.y, c.w, c.h, 8);
    g.fill();
  }
  const side = (c) => Math.min(c.w, c.h);
  roots(pen, square(cell(0), 0.3), side(cell(0)) * 0.12);
  // The subgroups of size 3 lie as the roots do that they keep.
  const c = cell(1, 0.07);
  for (let k = 0; k < 4; k++) turned(pen, k, square(c, 0.27), side(c) * 0.24);
  table(pen, cell(2, 0.08));
  blocks(pen, cell(3));
  const d = cell(4);
  const e = Math.min(d.w / 2.6, d.h / 2.2);
  const three = [[0, -0.5], [0.62, 0.52], [-0.62, 0.52]].map(([u, v]) => [d.x + d.w / 2 + u * e, d.y + d.h / 2 + v * e]);
  for (let k = 0; k < 3; k++) eight(pen, k, three, e * 0.5);
  const f = cell(5);
  tetra(pen, f.x + f.w / 2, f.y + f.h / 2, side(f) * 0.52);
};

// ── The neighbours: a small picture for each, and the one that is being read stands out ──────
const NEAR = [
  ["Numbers", (g, r, s) => {
    // The powers of 3 on division by 7 run through all six remainders.
    const at = (k) => [r * 0.8 * Math.sin((TAU * k) / 7), -r * 0.8 * Math.cos((TAU * k) / 7)];
    const walk = [1, 3, 2, 6, 4, 5];
    lines(g, walk.map(at), true);
    g.stroke();
    for (let k = 0; k < 7; k++) disc(g, ...at(k), r * 0.13, k ? (walk[Math.floor(s * 1.5) % 6] === k ? RED : INK) : "#FFF9E8");
  }],
  ["Fields", (g, r) => {
    const q = [[0, 0.85], [-0.6, 0], [0, 0], [0.6, 0], [0, -0.85]].map((v) => v.map((x) => x * r));
    for (const k of [1, 2, 3]) {
      lines(g, [q[0], q[k], q[4]]);
      g.stroke();
    }
    q.forEach((v, i) => disc(g, ...v, r * 0.14, i % 4 ? RED : INK));
  }],
  ["Linear algebra", (g, r, s) => {
    for (let k = -2; k < 3; k++) {
      lines(g, [[-r * 0.8, k * r * 0.34 + r * 0.25], [r * 0.8, k * r * 0.34 - r * 0.25]]);
      g.strokeStyle = k === 0 ? RED : INK;
      g.stroke();
    }
    disc(g, 0, 0, r * 0.1, RED);
    disc(g, r * 0.3 * Math.sin(s), r * 0.68 - r * 0.094 * Math.sin(s), r * 0.1, INK);
  }],
  ["Geometry", (g, r, s) => {
    const d = ((s * 0.25) % 1) * r * 0.55;
    g.beginPath();
    g.rect(-r * 0.9, -r * 0.9, r * 1.8, r * 1.8);
    g.clip();
    for (let i = -3; i < 3; i++)
      for (let j = -2; j < 3; j++) {
        const [x, y] = [i * r * 0.55 + d, j * r * 0.5];
        lines(g, [[x, y + r * 0.16], [x + r * 0.2, y - r * 0.16], [x + r * 0.32, y + r * 0.16]], true);
        g.fillStyle = (i + j) % 2 ? INK : RED;
        g.fill();
      }
  }],
  ["Topology", (g, r, s) => {
    g.beginPath();
    for (let k = 0; k <= 90; k++) {
      const a = (TAU * 3 * k) / 90;
      const v = [r * 0.6 * Math.cos(a), r * 0.17 * Math.sin(a) + r * 0.45 - (r * 1.25 * k) / 90];
      k ? g.lineTo(...v) : g.moveTo(...v);
    }
    g.stroke();
    g.beginPath();
    g.ellipse(0, r * 0.8, r * 0.6, r * 0.15, 0, 0, TAU);
    g.strokeStyle = RED;
    g.stroke();
    const k = (s * 0.12) % 1;
    const a = TAU * 3 * k;
    disc(g, r * 0.6 * Math.cos(a), r * 0.17 * Math.sin(a) + r * 0.45 - r * 1.25 * k, r * 0.1, INK);
    disc(g, r * 0.6 * Math.cos(a), r * 0.8 + r * 0.15 * Math.sin(a), r * 0.1, RED);
  }],
  ["Combinatorics", (g, r, s) => {
    g.beginPath();
    g.arc(0, 0, r * 0.68, 0, TAU);
    g.stroke();
    const a = Math.floor(s / 2) + ease(clamp((s % 2) * 2));
    [RED, INK, INK, RED, "#FFF9E8", INK].forEach((c, k) => disc(g, r * 0.68 * Math.cos((TAU * (k + a)) / 6), r * 0.68 * Math.sin((TAU * (k + a)) / 6), r * 0.2, c));
  }],
  ["Logic", (g, r) => {
    label(g, "abba", 0, -r * 0.12, r * 0.62, INK, 600);
    label(g, "= 1 ?", 0, r * 0.55, r * 0.56, RED, 600);
  }],
];
const around = (pen, b, ms) => {
  const { g, o } = pen;
  const part = o.stops[11];
  const list = (o.near ??= [...part.querySelectorAll("li")]);
  let own = -1;
  list.forEach((li, i) => {
    if (li.getBoundingClientRect().top < innerHeight * (o.narrow ? 0.8 : 0.55)) own = i;
  });
  const [cx, cy] = [b.x + b.w / 2, b.y + b.h / 2];
  const r = Math.min(b.w / 7.4, b.h / 7.2);
  const at = (i) => {
    const a = (TAU * i) / 7 - Math.PI / 2;
    return [cx + (b.w / 2 - r * 1.15) * Math.cos(a), cy + (b.h / 2 - r * 1.3) * Math.sin(a) * 1.04];
  };
  o.glow ??= Array(7).fill(0);
  NEAR.forEach(([name, paint], i) => {
    o.glow[i] = still ? Number(i === own) : mix(o.glow[i], Number(i === own), 0.12);
    const [x, y] = at(i);
    const big = 1 + 0.22 * o.glow[i];
    const alpha = own < 0 ? 0.9 : mix(0.4, 1, o.glow[i]);
    g.save();
    g.globalAlpha *= alpha;
    lines(g, [[mix(cx, x, 0.4), mix(cy, y, 0.4)], [mix(cx, x, 0.54), mix(cy, y, 0.54)]]);
    g.strokeStyle = i === own ? RED : INK;
    g.lineWidth = i === own ? 3 : 1.2;
    g.stroke();
    g.translate(x, y - r * 0.12);
    label(g, name, 0, r * big + (pen.narrow ? 11 : 17), pen.narrow ? 11 : 15, i === own ? RED : INK, 600);
    g.strokeStyle = INK;
    g.lineWidth = Math.max(1, r * 0.045);
    g.scale(big * 0.9, big * 0.9);
    paint(g, r, still ? 0 : ms / 1000);
    g.restore();
  });
  const s = Math.min(b.w, b.h) * 0.16;
  roots(pen, square({ x: cx - s, y: cy - s, w: 2 * s, h: 2 * s }, 0.24), s * 0.24);
};

/** The four things, small, and the four moves as buttons. */
const keys = (pen, x, y, w, h, small) => {
  const { g, o } = pen;
  const gap = o.narrow ? 6 : 10;
  const left = h * 1.25 * small;
  const u = Math.min((w - left - 3 * gap) / 4, o.narrow ? 70 : 104);
  const x0 = x + (w - left - 4 * u - 3 * gap) / 2;
  if (small > 0.01) {
    g.save();
    g.globalAlpha = small;
    roots(pen, square({ x: x0, y, w: h, h }, 0.27), h * 0.14);
    g.restore();
  }
  o.keys = KEYS.map((key, i) => ({ key, x: x0 + left + i * (u + gap), y, w: u, h }));
  o.keys.forEach((k) => {
    const lit = o.move && o.key === k.key;
    const ink = lit ? "#FFF9E8" : INK;
    g.beginPath();
    g.roundRect(k.x + 1, k.y + 1, k.w - 2, k.h - 2, 8);
    if (lit || o.over === k.key) {
      g.fillStyle = lit ? RED : blend(BACK, "#FFF9E8", 0.5);
      g.fill();
    }
    g.strokeStyle = lit ? RED : INK;
    g.lineWidth = 1.6;
    g.stroke();
    const q = square({ x: k.x, y: k.y, w: k.w, h: k.h }, 0.24);
    const m = MOVES[k.key];
    q.forEach((v, i) => {
      disc(g, ...v, 2.8, ink);
      if (m[i] === i) return;
      const [a, b] = [travel(v, q[m[i]], 0.2, m[m[i]] === i ? 0.18 : 0), travel(v, q[m[i]], 0.8, m[m[i]] === i ? 0.18 : 0)];
      g.strokeStyle = ink;
      g.lineWidth = 1.7;
      lines(g, [a, b]);
      g.stroke();
      const t = Math.atan2(b[1] - a[1], b[0] - a[0]);
      lines(g, [[b[0] - 5 * Math.cos(t - 0.6), b[1] - 5 * Math.sin(t - 0.6)], b, [b[0] - 5 * Math.cos(t + 0.6), b[1] - 5 * Math.sin(t + 0.6)]]);
      g.stroke();
    });
  });
};
