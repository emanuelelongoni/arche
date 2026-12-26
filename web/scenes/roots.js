// The solutions of an equation as points that change places. Their past hangs below them as a braid,
// and clocks show the coefficients, and roots that are followed while the points dance.
import { clamp, hint, still, used } from "./engine.js";

const BACK = "#231338";
const DEEP = "#190B2B";
const PALE = "#F3EAFB";
const HOME = "#7FE0C4";
const ROOT = ["#FF6B5E", "#FFC94D", "#5FC8FF", "#F58AE0", "#B7E35B"];
const FACE = "Alegreya, serif";
const TAU = 2 * Math.PI;

// ── Complex numbers ──────────────────────────────────────────────────────────────────────────
const add = (...z) => z.reduce((a, b) => [a[0] + b[0], a[1] + b[1]]);
const sub = (a, b) => [a[0] - b[0], a[1] - b[1]];
const mul = (...z) => z.reduce((a, b) => [a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0]]);
const by = (z, k) => [z[0] * k, z[1] * k];
const size = (z) => Math.hypot(...z);
const turn = (a) => [Math.cos(a), Math.sin(a)];
/** The n-th root of z that is nearest to the one before. */
const follow = (z, n, last) => {
  const r = size(z) ** (1 / n);
  const a = Math.atan2(z[1], z[0]) / n;
  let best = null;
  for (let k = 0; k < n; k++) {
    const w = by(turn(a + (TAU * k) / n), r);
    if (!best || (last && size(sub(w, last)) < size(sub(best, last)))) best = w;
  }
  return best;
};
/** s[k] is the sum of the products of k of the points. */
const sums = (x) => x.reduce((s, r) => [...s, [0, 0]].map((v, k) => (k ? add(v, mul(s[k - 1], r)) : v)), [[1, 0]]);
const spread = (x) => {
  let d = [1, 0];
  for (let i = 0; i < x.length; i++) for (let j = 0; j < i; j++) d = mul(d, sub(x[i], x[j]), sub(x[i], x[j]));
  return d;
};

// ── What the clocks show: each a function of the points and of what the clocks before it say ─
const coefficient = (k) => ({ name: `a${"₀₁₂₃₄₅"[k]}`, at: (x) => by(sums(x)[k], (-1) ** k) });
const W = turn(TAU / 3);
const V = turn(-TAU / 3);
/** A root of `of`, which is followed. What stands under it is kept, so that one can see whether a step is too large for it. */
const under = (n, of, first = () => null) => Object.assign((x, said, last) => follow(of(x, said), n, last ?? first(x)), { of });
const FIVE = [1, 2, 3, 4, 5].map(coefficient);
const TWO = [{ ...coefficient(1), name: "b" }, { ...coefficient(2), name: "c" }, { name: "D", at: spread }, { name: "√D", root: true, at: under(2, spread, (x) => sub(x[0], x[1])) }];
const NEAR = [[-0.02, -0.06], [-0.22, -0.03]];
const THREE = [
  { name: "D", at: spread },
  { name: "√D", root: true, at: under(2, spread) },
  { name: "∛D", root: true, at: under(3, spread) },
  { name: "√(−a₃+…)", root: true, at: under(2, (x) => add(sums(x)[3], NEAR[0])) },
  { name: "∛(a₂+…)", root: true, at: under(3, (x) => add(sums(x)[2], NEAR[1])) },
];
const U = (x) => add(x[0], mul(W, x[1]), mul(V, x[2]));
const Q = (x) => add(x[0], mul(V, x[1]), mul(W, x[2]));
const CUBE = [
  { name: "u", root: true, at: U },
  { name: "v", root: true, at: Q },
  { name: "u³", at: (x) => mul(U(x), U(x), U(x)) },
  { name: "v³", at: (x) => mul(Q(x), Q(x), Q(x)) },
  { name: "u³+v³", at: (x) => add(mul(U(x), U(x), U(x)), mul(Q(x), Q(x), Q(x))) },
];
/** A square root, a cube root of what contains it, and a square root of what contains that. */
export const nested = (c) => [
  { name: "√", root: true, at: under(2, (x) => add(sums(x)[x.length], c[0])) },
  { name: "∛(√)", root: true, at: under(3, (x, said) => add(said[0], c[1])) },
  { name: "√(∛(√))", root: true, at: under(2, (x, said) => add(said[1], c[2])) },
];
// The fixed numbers are chosen so that each root does go round when the dance is not yet deep enough for it.
const FOUR_IN = nested([[0.2, -0.08], [-0.4, -0.17], [-0.29, -0.6]]);
const FIVE_IN = nested([[0.12, 0.11], [-0.34, -0.15], [-0.25, 0.36]]);

// ── Dances ───────────────────────────────────────────────────────────────────────────────────
const back = (dance) => dance.map((m) => ({ ...m, back: !m.back })).reverse();
const between = (a, b) => [...a, ...b, ...back(a), ...back(b)];
const round = (...places) => ({ places, back: false });
/** Three places go round once: p to q to r to p. For five places it is a commutator of two dances of the same kind. */
export const five = (depth, [p, q, r] = [0, 1, 2]) => {
  if (!depth) return [round(p, q, r)];
  const [d, e] = [0, 1, 2, 3, 4].filter((v) => ![p, q, r].includes(v));
  return between(five(depth - 1, [p, q, d]), five(depth - 1, [q, e, r]));
};
export const four = (depth, k = 0) => {
  if (depth === 1) return k ? between([round(1, 2)], [round(2, 3)]) : between([round(0, 1)], [round(1, 2)]);
  if (depth === 2 && k) return between(four(1, 1), four(1, 0).concat(four(1, 1)));
  return between(four(depth - 1, 0), four(depth - 1, 1));
};
const places = (n) => (n === 2 ? [[-0.62, 0.12], [0.62, -0.12]] : [...Array(n).keys()].map((i) => by(turn(-Math.PI / 2 - 0.2 + (TAU * i) / n + 0.09 * Math.sin(5 * i + 1)), 0.74 + 0.05 * Math.cos(3 * i))));
/** Where whatever began at one of the places of a move is after the share t of it. */
const along = (home, move, i, t) => {
  const s = move.back ? 1 - t : t;
  const m = move.places;
  const start = move.back ? m[(m.indexOf(i) + m.length - 1) % m.length] : i;
  const [a, b] = [home[start], home[m[(m.indexOf(start) + 1) % m.length]]];
  const e = s * s * (3 - 2 * s);
  if (m.length === 2) {
    const mid = by(add(a, b), 0.5);
    const arm = sub(a, mid);
    return add(mid, mul(arm, [Math.cos(Math.PI * e), 0]), mul(arm, [0, 0.62 * Math.sin(Math.PI * e)]));
  }
  const way = sub(b, a);
  return add(a, by(way, e), mul(way, [0, -0.1 * Math.sin(Math.PI * e)]));
};

const APART = 0.09;
const PACE = 0.02;
/** The way from one point towards another in small steps. Two points never meet: whatever is in the way is passed by on a circle. */
export const lead = (from, z, others) => {
  const way = [];
  let at = from;
  for (let k = 0; k < 400 && size(sub(z, at)) > 1e-9; k++) {
    const left = sub(z, at);
    let next = size(left) <= PACE ? z : add(at, by(left, PACE / size(left)));
    const other = others.find((v) => size(sub(next, v)) < APART);
    if (other) {
      const [arm, aim] = [sub(at, other), sub(z, other)];
      const a = Math.atan2(arm[1], arm[0]);
      let rest = Math.atan2(aim[1], aim[0]) - a;
      rest = Math.atan2(Math.sin(rest), Math.cos(rest));
      const most = PACE / APART;
      next = add(other, by(turn(a + clamp(rest, -most, most)), APART));
      const moved = size(sub(next, at));
      if (moved < 1e-6 || moved > 3 * PACE || others.some((v) => v !== other && size(sub(next, v)) < APART)) break;
    }
    way.push(next);
    at = next;
  }
  return way;
};

const STEPS = 48;
export const stage = (n, clocks, own = null) => {
  const home = own ?? places(n);
  const o = { n, home, clocks, x: home.map((z) => [...z]), stand: home.map((_, i) => i), dance: [], done: 0, t: 0, past: [], total: 0 };
  o.start = say(o, []);
  o.said = o.start;
  o.tracks = clocks.map((_, i) => [o.start[i]]);
  o.past = [o.x];
  return o;
};
const say = (o, last) => {
  const said = [];
  o.clocks.forEach((c, i) => said.push(c.at(o.x, said, last[i])));
  return said;
};
const note = (o) => {
  o.said = say(o, o.said);
  o.said.forEach((z, i) => {
    o.tracks[i].push(z);
    if (o.tracks[i].length > 5000) o.tracks[i].splice(0, 1000);
  });
  o.past.push(o.x);
  if (o.past.length > 6400) o.past.splice(0, 1600);
};
/** Goes on to other places in a straight line, in steps so small that nothing under a root moves by more than half its size. False if it would become zero. */
export const advance = (o, x, deep = 0) => {
  const [from, said] = [o.x, o.said];
  const under = () => o.clocks.map((c, i) => c.at.of?.(o.x, o.said, i) ?? null);
  const old = under();
  o.x = x;
  o.said = say(o, said);
  const fresh = under();
  const small = old.every((r, i) => !r || size(sub(fresh[i], r)) <= size(r) / 2);
  Object.assign(o, { x: from, said });
  if (small) {
    o.x = x;
    note(o);
    return true;
  }
  if (deep > 40) return false;
  return advance(o, from.map((z, i) => by(add(z, x[i]), 0.5)), deep + 1) && advance(o, x, deep + 1);
};
/** One small step of a dance; roots stay with their colour, and `stand` says which place each one holds. */
export const step = (o) => {
  const move = o.dance[o.done];
  if (!move) return false;
  o.t += 1;
  const t = o.t / STEPS;
  o.x = o.x.map((z, i) => (move.places.includes(o.stand[i]) ? along(o.home, move, o.stand[i], t) : z));
  if (o.t >= STEPS) {
    const m = move.places;
    const d = move.back ? m.length - 1 : 1;
    o.stand = o.stand.map((p) => (m.includes(p) ? m[(m.indexOf(p) + d) % m.length] : p));
    o.x = o.stand.map((p) => [...o.home[p]]);
    Object.assign(o, { t: 0, done: o.done + 1 });
  }
  note(o);
  return true;
};
export const isHome = (o, i) => size(sub(o.said[i], o.start[i])) < 0.012 * (0.2 + size(o.start[i]));

export default {
  setup() {
    const o = this;
    const make = [
      () => stage(5, FIVE),
      () => stage(2, TWO),
      () => stage(3, THREE),
      () => stage(3, CUBE),
      () => stage(4, FOUR_IN),
      () => stage(5, FIVE_IN),
      () => stage(5, [], solutions()),
    ];
    Object.assign(o, { make, on: 0, s: make[0](), held: null, clock: performance.now() });
    /** A new dance begins with everything at home, and the reader sees how many steps it has. */
    const go = (k, dance, seconds) => () => {
      if (o.on !== k || dance) Object.assign(o, { on: k, s: o.make[k]() });
      o.s.dance = typeof dance === "function" ? dance() : dance;
      o.s.rate = (o.s.dance.length * STEPS) / seconds;
      o.owed = 0;
      if (still) while (step(o.s));
    };
    const [a, b] = [[round(0, 1)], [round(1, 2)]];
    const mixed = () => [...Array(7).keys()].map(() => {
      const p = Math.floor(Math.random() * 5);
      return round(p, (p + 1) % 5);
    });
    const act = {
      swap: go(0, [round(0, 1)], 1.6),
      turn: go(0, [round(0, 1, 3)], 2),
      random: go(0, mixed, 5),
      two: go(1, [round(0, 1)], 2.4),
      twice: go(1, [round(0, 1), round(0, 1)], 4.4),
      a: go(2, a, 2),
      b: go(2, b, 2),
      ab: go(2, between(a, b), 8),
      third: go(3, [round(0, 1, 2)], 2.6),
      mirror: go(3, [round(1, 2)], 2.2),
      four1: go(4, four(1), 6),
      four2: go(4, four(2), 13),
      four3: go(4, four(3), 26),
      five1: go(5, five(1), 6),
      five2: go(5, five(2), 13),
      five3: go(5, five(3), 26),
    };
    o.el.addEventListener("click", (e) => {
      const name = e.target.closest?.("[data-do]")?.dataset.do;
      if (act[name]) {
        used.roots = 1;
        act[name]();
      }
    });
    const at = (e) => {
      const r = o.cv.getBoundingClientRect();
      return [e.clientX - r.left, e.clientY - r.top];
    };
    const near = (q) => {
      if (!o.disc || o.on === 6) return null;
      const all = o.s.x.map((z, i) => [size(sub(o.disc.to(z), q)), i]).sort((p, r) => p[0] - r[0]);
      return all[0][0] < 34 ? all[0][1] : null;
    };
    o.cv.addEventListener("pointerdown", (e) => {
      const i = near(at(e));
      if (i === null) return;
      used.roots = 1;
      while (o.s.done < o.s.dance.length && step(o.s));
      o.held = i;
      o.cv.setPointerCapture(e.pointerId);
      e.preventDefault();
    });
    o.cv.addEventListener("pointermove", (e) => {
      const q = at(e);
      if (o.held === null) {
        o.cv.style.cursor = near(q) === null ? "" : "grab";
        return;
      }
      o.cv.style.cursor = "grabbing";
      let z = o.disc.from(q);
      if (size(z) > 1) z = by(z, 1 / size(z));
      const rest = o.s.x.filter((_, j) => j !== o.held);
      for (const w of lead(o.s.x[o.held], z, rest)) if (!advance(o.s, o.s.x.map((v, j) => (j === o.held ? w : v)))) break;
    });
    const end = () => {
      if (o.held === null) return;
      // A point that is let go near a place takes it, if the place is free.
      const s = o.s;
      const rest = s.x.filter((_, j) => j !== o.held);
      const spot = s.home.findIndex((h) => size(sub(h, s.x[o.held])) < 0.14 && !rest.some((v) => size(sub(v, h)) < APART));
      const way = spot < 0 ? [] : lead(s.x[o.held], s.home[spot], rest);
      for (const w of way) if (!advance(s, s.x.map((v, j) => (j === o.held ? w : v)))) break;
      if (spot >= 0 && size(sub(s.x[o.held], s.home[spot])) < 1e-6) s.stand[o.held] = spot;
      o.held = null;
    };
    o.cv.addEventListener("pointerup", end);
    o.cv.addEventListener("pointercancel", end);
    o.cv.addEventListener("touchstart", (e) => {
      if (o.held !== null) e.preventDefault();
    }, { passive: false });
  },

  draw(p) {
    const o = this;
    const g = o.cv.getContext("2d");
    const now = performance.now();
    const dt = Math.min(0.05, (now - o.clock) / 1000);
    o.clock = now;
    const k = clamp(Math.round(p), 0, 6);
    if (k !== o.on && o.held === null) Object.assign(o, { on: k, s: o.make[k]() });
    if (o.s.done < o.s.dance.length) {
      o.owed = (o.owed ?? 0) + dt * o.s.rate;
      for (; o.owed >= 1; o.owed -= 1) step(o.s);
    }
    g.setTransform(o.d, 0, 0, o.d, 0, 0);
    g.fillStyle = BACK;
    g.fillRect(0, 0, o.w, o.h);
    g.save();
    g.globalAlpha = clamp(1.6 - 2.6 * Math.abs(p - k));
    show(g, o, o.r, o.narrow);
    g.restore();
  },
};

/** The five solutions of x⁵ - x - 1 = 0, by the method of Weierstrass, in the measure of the disc. */
const solutions = () => {
  let x = [...Array(5).keys()].map((i) => mul([0.4, 0.9], turn(1.3 * i)));
  for (let k = 0; k < 200; k++)
    x = x.map((z, i) => {
      const value = add(mul(z, z, z, z, z), by(z, -1), [-1, 0]);
      const under = x.reduce((a, w, j) => (j === i ? a : mul(a, sub(z, w))), [1, 0]);
      return sub(z, by(mul(value, [under[0], -under[1]]), 1 / size(under) ** 2));
    });
  return x.map((z) => by([z[0], -z[1]], 0.7));
};

// ── Drawing ──────────────────────────────────────────────────────────────────────────────────
const word = (g, text, x, y, px, colour = PALE, align = "center", weight = 400) => {
  g.font = `${weight} ${px}px ${FACE}`;
  g.textAlign = align;
  g.fillStyle = colour;
  g.fillText(text, x, y);
};
const ring = (g, x, y, rx, ry, colour, width, fill = null) => {
  g.beginPath();
  g.ellipse(x, y, rx, ry, 0, 0, TAU);
  if (fill) {
    g.fillStyle = fill;
    g.fill();
  }
  if (!width) return;
  g.strokeStyle = colour;
  g.lineWidth = width;
  g.stroke();
};

const show = (g, o, b, small) => {
  const s = o.s;
  const alone = o.on === 6;
  const flat = alone ? 1 : 0.42;
  const R = alone ? Math.min(b.w, b.h) * 0.42 : Math.min(b.w * 0.42, b.h * 0.44);
  const cx = b.x + b.w / 2;
  const cy = alone ? b.y + b.h * 0.46 : b.y + R * flat + (small ? 6 : 14);
  const to = ([u, v]) => [cx + R * u, cy + R * v * flat];
  o.disc = { to, from: ([x, y]) => [(x - cx) / R, (y - cy) / (R * flat)] };
  const px = small ? 15 : 21;
  const dot = small ? 9 : 13;
  ring(g, cx, cy, R * 1.12, R * 1.12 * flat, "rgba(243,234,251,.28)", 1.2, DEEP);
  if (alone) {
    for (const r of [1]) ring(g, cx, cy, R * 0.7 * r, R * 0.7 * r, "rgba(243,234,251,.25)", 1);
    g.fillStyle = "rgba(243,234,251,.25)";
    g.fillRect(cx - R * 1.12, cy - 0.5, R * 2.24, 1);
    g.fillRect(cx - 0.5, cy - R * 1.12, 1, R * 2.24);
    word(g, "0", cx - 10, cy + px, px * 0.8, PALE);
    word(g, "1", cx + R * 0.7 + 9, cy + px, px * 0.8, PALE);
    s.x.forEach((z, i) => {
      const [x, y] = to(z);
      ring(g, x, y, dot, dot, BACK, 2, ROOT[i]);
      const [re, im] = [z[0] / 0.7, -z[1] / 0.7];
      const text = Math.abs(im) < 1e-6 ? re.toFixed(4) : `${re.toFixed(2).replace("-", "−")} ${im < 0 ? "−" : "+"} ${Math.abs(im).toFixed(2)}i`;
      word(g, text, x, y + (y > cy ? dot + px : -dot - 7), px * 0.85, ROOT[i]);
    });
    word(g, "x⁵ − x − 1 = 0", cx, b.y + b.h * 0.99, px * 1.3);
    return;
  }

  // The braid. What is long past lies further down; a dance fits into the room that there is.
  const floor = b.y + b.h * (small ? 0.68 : 0.7);
  const room = floor - cy - R * flat * 0.8;
  const planned = Math.max(s.past.length, s.past.length + (s.dance.length - s.done) * STEPS);
  const fall = room / Math.max(planned, 130);
  const last = s.past.length - 1;
  const every = Math.max(1, Math.floor(s.past.length / 700));
  const wide = clamp(fall * 26, small ? 1.6 : 2.2, small ? 5 : 7.5);
  const pieces = [];
  for (let k = last; k > 0; k -= every) {
    const j = Math.max(0, k - every);
    for (let i = 0; i < s.n; i++) {
      const [a, c] = [s.past[k][i], s.past[j][i]];
      if (!a || !c) continue;
      const [A, C] = [to(a), to(c)];
      pieces.push([a[1] + c[1], A[0], A[1] + (last - k) * fall, C[0], C[1] + (last - j) * fall, i]);
    }
  }
  // Whatever stands further in front is drawn later, with a dark edge, so that one thread passes over the other.
  pieces.sort((u, v) => u[0] - v[0]);
  const bands = 14;
  for (let q = 0; q < bands; q++) {
    const part = pieces.slice(Math.floor((q * pieces.length) / bands), Math.floor(((q + 1) * pieces.length) / bands));
    for (const [width, edge] of [[wide + (small ? 2.5 : 4), true], [wide, false]])
      for (let i = 0; i < s.n; i++) {
        g.beginPath();
        for (const v of part) if (v[5] === i) {
          g.moveTo(v[1], v[2] - 0.4);
          g.lineTo(v[3], v[4] + 0.4);
        }
        g.strokeStyle = edge ? BACK : ROOT[i];
        g.lineWidth = width;
        g.lineCap = edge ? "butt" : "round";
        g.stroke();
      }
  }
  // The places, each with a ring in the colour of the one that began there.
  s.home.forEach((h, i) => {
    const [x, y] = to(h);
    ring(g, x, y, dot * 1.55, dot * 1.55 * 0.62, ROOT[i], 1.6);
    // Beside the ring the number of the place, away from the middle.
    if (o.on === 2 || o.on > 3) word(g, `${i + 1}`, x + (h[0] < 0 ? -1 : 1) * dot * 2.3, y + px * 0.3, px * 0.95);
  });
  s.x.forEach((z, i) => {
    const [x, y] = to(z);
    ring(g, x, y, dot, dot, BACK, 2, ROOT[i]);
    if (o.on === 1 || o.on === 3) word(g, `${i + 1}`, x, y + dot * 0.42, dot * 1.3, BACK, "center", 600);
  });

  // The clocks.
  const m = s.clocks.length;
  const r = Math.min(small ? 25 : 42, (b.w / m) * 0.42);
  const y = b.y + b.h - r - (small ? 4 : 8);
  const moving = s.done < s.dance.length || o.held !== null;
  s.clocks.forEach((c, i) => {
    const x = b.x + (b.w * (i + 0.5)) / m;
    const unit = size(s.start[i]) || 1;
    const spot = (z) => {
      const l = size(z) / unit;
      return l < 1e-9 ? [x, y] : [x + ((z[0] / unit / l) * r * l) / (l + 0.8), y - ((z[1] / unit / l) * r * l) / (l + 0.8)];
    };
    const there = isHome(s, i);
    ring(g, x, y, r, r, "rgba(243,234,251,.35)", 1, DEEP);
    const t = s.tracks[i];
    const jump = Math.max(1, Math.floor(t.length / 900));
    g.beginPath();
    for (let k = 0; k < t.length; k += jump) g.lineTo(...spot(t[k]));
    g.lineTo(...spot(s.said[i]));
    g.strokeStyle = c.root ? "rgba(127,224,196,.55)" : "rgba(243,234,251,.42)";
    g.lineWidth = 1.1;
    g.stroke();
    g.fillStyle = "rgba(243,234,251,.6)";
    g.fillRect(x - 1, y - 1, 2, 2);
    ring(g, ...spot(s.start[i]), small ? 6 : 8, small ? 6 : 8, there ? HOME : PALE, 1.6);
    ring(g, ...spot(s.said[i]), small ? 3 : 4.2, small ? 3 : 4.2, "", 0, there ? HOME : "#FF8A7A");
    word(g, c.name, x, y - r - (small ? 6 : 9), px * (small ? 0.86 : 0.9), !moving && !there ? "#FF8A7A" : PALE);
  });

  if (!used.roots) hint(g, "roots", "Drag a point", cx, cy + R * 0.06, 1, PALE, `600 ${px}px ${FACE}`);
  // What has come of it.
  if (moving) {
    if (s.dance.length > 4 && s.done < s.dance.length) word(g, `${s.done + 1} of ${s.dance.length}`, b.x + b.w, b.y + (small ? 2 : 6), px * 0.9, PALE, "right");
    return;
  }
  const placed = s.x.every((z) => s.home.some((h) => size(sub(h, z)) < 1e-6));
  if (!placed || last < 8) return;
  const away = s.x.filter((z, i) => size(sub(z, s.home[i])) > 1e-6).length;
  const lost = s.clocks.filter((_, i) => !isHome(s, i)).length;
  const count = ["no point", "one point", "two points", "three points", "four points", "five points"];
  const points = away ? `${count[away]} elsewhere` : "every point is home";
  const clocks = lost ? (lost === m ? "no clock is home" : `${lost} of ${m} clocks not home`) : "every clock is home";
  word(g, `${points[0].toUpperCase()}${points.slice(1)}, ${clocks}`, cx, y - r - (small ? 26 : 40), px, lost ? PALE : HOME, "center", 600);
};
