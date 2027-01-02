// Sentences as games: the reader presses a point in one of two worlds, and the page answers in the other.
import { clamp, hint, mix, past, seg, still, used } from "./engine.js";

const BACK = "#F5C5B4";
const INK = "#26101C";
const PAGE = "#0B5A5E";
const LIGHT = "#FFF3EA";
const GOLD = "#F2A900";
const FACE = "Zilla, serif";
const TAU = 2 * Math.PI;
const FAR = 99;

// ── Worlds in a row. A point is [block, place]; between blocks there is no last step ────────
const dist = (p, q) => (p[0] === q[0] ? q[1] - p[1] : Infinity);
const before = (p, q) => p[0] < q[0] || (p[0] === q[0] && p[1] < q[1]);
const like = (p, q) => p[0] === q[0] && p[1] === q[1];
const row = (n) => ({ points: [...Array(n).keys()].map((i) => [0, i]), walls: [[0, -1], [0, n]], at: (p) => (n < 2 ? 0.5 : p[1] / (n - 1)), name: `${n} points` });
const NUMBERS = { points: [...Array(42).keys()].map((i) => [0, i]), walls: [[0, -1], [FAR, 0]], at: ([, i]) => 1 - 0.915 ** i, name: "0, 1, 2, …", open: true };
const BEYOND = {
  points: [...[...Array(42).keys()].map((i) => [0, i]), ...[...Array(61).keys()].map((i) => [1, i - 30])],
  walls: [[0, -1], [FAR, 0]],
  at: ([c, i]) => (c ? 0.76 + 0.24 * Math.tanh(i / 9) : 0.46 * (1 - 0.9 ** i)),
  name: "0, 1, 2, … and all the integers after them",
  open: true,
};

const fresh = (a, b, rounds) => ({ worlds: [a, b], rounds, picks: [], end: null, when: 0 });
/** The gaps between neighbours among the chosen points and the walls, side by side in both worlds. */
const gaps = (game) => {
  const [L, R] = [0, 1].map((k) => game.worlds.map((w) => w.walls[k]));
  const all = [L, ...game.picks.map((q) => q.points).sort((p, q) => (before(p[0], q[0]) ? -1 : 1)), R];
  return all.slice(1).map((q, i) => ({ from: all[i], to: q, size: [0, 1].map((k) => dist(all[i][k], q[k])) }));
};
const safe = (d, e, r) => d === e || (d >= 2 ** r && e >= 2 ** r);

/** A press, and the best answer that there is. */
const press = (game, side, p, now) => {
  if (game.end) Object.assign(game, { picks: [], end: null });
  const other = 1 - side;
  const left = game.rounds - game.picks.length - 1;
  const old = game.picks.find((q) => like(q.points[side], p));
  let answer = old?.points[other] ?? null;
  if (!old) {
    const gap = gaps(game).find((q) => before(q.from[side], p) && before(p, q.to[side]));
    const [d1, d2] = [dist(gap.from[side], p), dist(p, gap.to[side])];
    const e = gap.size[other];
    const fromLeft = (k) => [gap.from[other][0], gap.from[other][1] + k];
    const fromRight = (k) => [gap.to[other][0], gap.to[other][1] - k];
    const h = 2 ** left;
    if (gap.size[side] === e && e < Infinity) answer = fromLeft(d1);
    else if (e === Infinity) answer = d1 < h ? fromLeft(d1) : d2 < h ? fromRight(d2) : fromLeft(h);
    else if (e > 1) {
      const all = [...Array(e - 1).keys()].map((k) => k + 1);
      const wish = d1 < Infinity ? d1 : Math.min(h, e - 1);
      const good = all.filter((k) => safe(d1, k, left) && safe(d2, e - k, left));
      const from = good.length ? good : all;
      answer = fromLeft(from.reduce((a, k) => (Math.abs(k - wish) < Math.abs(a - wish) ? k : a)));
    }
  }
  if (!answer) {
    game.end = "you";
    game.lost = { side, p };
    game.when = now;
    return;
  }
  const points = [];
  points[side] = p;
  points[other] = answer;
  game.picks.push({ points, side });
  game.when = now;
  if (game.picks.length === game.rounds) game.end = "page";
};
/** The move of somebody who knows how: the middle of the longer of two gaps that differ and can still be told apart. */
const clever = (game) => {
  const r = game.rounds - game.picks.length;
  const gap = gaps(game).find((q) => !safe(...q.size, r));
  if (!gap) return null;
  const side = gap.size[0] > gap.size[1] ? 0 : 1;
  const k = gap.size[side] === Infinity ? 2 ** (r - 1) : Math.floor(gap.size[side] / 2);
  return [side, [gap.from[side][0], gap.from[side][1] + k]];
};

// ── The line and the fractions ───────────────────────────────────────────────────────────────
const HOLES = [[Math.SQRT2, "√2"], [Math.PI, "π"], [Math.E, "e"], [Math.sqrt(5) / 4, ""], [Math.sqrt(7) - 0.55, ""], [Math.cbrt(50), ""]];
/** The fraction with the smallest denominator strictly between two numbers. */
const simple = (lo, hi) => {
  let [a, b, c, d] = [0, 1, 1, 0];
  for (let i = 0; i < 4000; i++) {
    const [p, q] = [a + c, b + d];
    if (p / q <= lo) [a, b] = [p, q];
    else if (p / q >= hi) [c, d] = [p, q];
    else return [p, q];
  }
  return [Math.round(((lo + hi) / 2) * 1e6), 1e6];
};

const throwCoins = (n = 44) => {
  const points = [];
  while (points.length < n) {
    const [a, r] = [Math.random() * TAU, Math.sqrt(Math.random())];
    const q = [r * Math.cos(a), r * Math.sin(a)];
    if (points.every((v) => Math.hypot(v[0] - q[0], v[1] - q[1]) > 0.19)) points.push(q);
  }
  const joined = points.map(() => Array(n).fill(false));
  for (let i = 0; i < n; i++) for (let j = 0; j < i; j++) joined[i][j] = joined[j][i] = Math.random() < 0.5;
  return { points, joined, wishes: new Map() };
};

export default {
  setup() {
    const o = this;
    const now = () => performance.now();
    Object.assign(o, {
      open: fresh(row(6), row(7), 3),
      rows: fresh(row(7), row(8), 3),
      beyond: fresh(NUMBERS, BEYOND, 3),
      last: fresh(row(7), row(8), 3),
      line: [],
      one: null,
      graph: throwCoins(),
      show: null,
      spots: [],
    });
    const pair = (a, b, n = 3) => () => (o.rows = fresh(row(a), row(b), n));
    const act = {
      retry: () => Object.assign(o, { open: fresh(row(6), row(7), 3), show: null }),
      show: () => Object.assign(o, { open: fresh(row(6), row(7), 3), show: { game: "open", next: now() + 500 } }),
      five: pair(5, 6),
      seven: pair(7, 8),
      long: pair(7, 20),
      fourth: () => (o.rows = fresh(...o.rows.worlds, Math.min(5, o.rows.rounds + 1))),
      clear: () => (o.line = []),
      throw: () => (o.graph = throwCoins()),
      wishless: () => o.graph.wishes.clear(),
      three: () => Object.assign(o, { last: fresh(row(7), row(8), 3), show: { game: "last", next: now() + 500 } }),
      four: () => Object.assign(o, { last: fresh(row(7), row(8), 4), show: { game: "last", next: now() + 500 } }),
    };
    o.el.addEventListener("click", (e) => act[e.target.closest?.("[data-do]")?.dataset.do]?.());
    const at = (e) => {
      const r = o.cv.getBoundingClientRect();
      return [e.clientX - r.left, e.clientY - r.top];
    };
    /** The nearest thing that can be pressed. */
    const near = ([x, y]) => {
      let best = null;
      for (const s of o.spots) {
        const d = Math.hypot(x - s.x, (y - s.y) * (s.flat ?? 1));
        if (d < s.r && (!best || d < best.d)) best = { d, s };
      }
      return best?.s;
    };
    o.cv.addEventListener("pointermove", (e) => {
      o.over = near(at(e));
      o.cv.style.cursor = o.over ? "pointer" : "";
    });
    o.cv.addEventListener("pointerleave", () => (o.over = null));
    o.cv.addEventListener("click", (e) => {
      const q = at(e);
      const s = near(q);
      if (!s) return;
      used.game = true;
      o.show = null;
      s.act(...q);
    });
  },

  draw(p) {
    const o = this;
    const g = o.cv.getContext("2d");
    const ms = performance.now();
    g.setTransform(o.d, 0, 0, o.d, 0, 0);
    g.fillStyle = BACK;
    g.fillRect(0, 0, o.w, o.h);
    o.spots = [];
    const pen = { g, o, ms, small: o.narrow, size: o.narrow ? 15 : 21 };
    const box = { ...o.r };
    const on = (i) => clamp(1 - 2.4 * Math.abs(p - i));
    const show = (alpha, f) => {
      if (alpha <= 0.01) return;
      g.save();
      g.globalAlpha *= alpha;
      // What is hardly there cannot be pressed.
      const keep = [...o.spots];
      f();
      if (alpha < 0.5) o.spots = keep;
      g.restore();
    };
    if (o.show && ms > o.show.next) {
      const game = o[o.show.game];
      const move = game.end ? null : (clever(game) ?? [1, game.worlds[1].points[Math.floor(Math.random() * game.worlds[1].points.length)]]);
      if (move) press(game, ...move, ms);
      o.show = game.end ? null : { ...o.show, next: ms + 1600 };
    }
    const arena = (game) => () => play(pen, box, game);
    show(on(0), arena(o.open));
    show(on(1), () => single(pen, box, seg(past(o, "one"), -60, 60)));
    show(on(2), arena(o.open));
    show(on(3), arena(o.rows));
    const beyond = seg(past(o, "beyond"), -40, 100);
    show(on(4) * (1 - beyond), () => dense(pen, box));
    show(on(4) * beyond, arena(o.beyond));
    show(on(5), () => chance(pen, box));
    show(on(6), arena(o.last));
  },
};

// ── Drawing ──────────────────────────────────────────────────────────────────────────────────
const word = (g, text, x, y, size, colour = INK, align = "center", weight = 400) => {
  g.font = `${weight} ${size}px ${FACE}`;
  g.textAlign = align;
  g.fillStyle = colour;
  g.fillText(text, x, y);
};
const dot = (g, x, y, r, colour, rim = null) => {
  g.beginPath();
  g.arc(x, y, r, 0, TAU);
  g.fillStyle = colour;
  g.fill();
  if (!rim) return;
  g.strokeStyle = rim;
  g.lineWidth = 2;
  g.stroke();
};
const stroke = (g, points, colour, width, dash = []) => {
  g.beginPath();
  points.forEach((q, i) => (i ? g.lineTo(...q) : g.moveTo(...q)));
  g.strokeStyle = colour;
  g.lineWidth = width;
  g.setLineDash(dash);
  g.stroke();
  g.setLineDash([]);
};
/** A chosen point: a chip with the number of the round, dark for the reader, green for the page. */
const chip = (g, x, y, r, text, mine) => {
  dot(g, x, y, r, mine ? INK : PAGE);
  word(g, text, x, y + r * 0.42, r * 1.25, LIGHT, "center", 600);
};

const play = (pen, b, game) => {
  const { g, o, ms, small, size } = pen;
  const Y = [b.y + b.h * 0.3, b.y + b.h * 0.64];
  const pad = small ? 24 : 36;
  const X = (k, p) => b.x + pad + (b.w - 2 * pad) * game.worlds[k].at(p);
  const chipR = small ? 13 : 18;
  // The rounds: played, and still to come.
  for (let i = 0; i < game.rounds; i++) dot(g, b.x + 10 + i * (small ? 22 : 28), b.y + 10, small ? 6 : 8, i < game.picks.length ? INK : BACK, INK);
  const fade = still ? 1 : clamp((ms - game.when - 260) / 420);
  const n = game.picks.length;
  game.picks.forEach((q, i) => {
    const t = i === n - 1 ? fade : 1;
    const [from, to] = [q.side, 1 - q.side];
    const A = [X(from, q.points[from]), Y[from]];
    const B = [X(to, q.points[to]), Y[to]];
    stroke(g, [A, [mix(A[0], B[0], t), mix(A[1], B[1], t)]], INK, 1.6);
  });
  game.worlds.forEach((w, k) => {
    const wide = Math.min(small ? 9 : 13, ((b.w - 2 * pad) / Math.max(1, w.points.length - 1)) * 0.36);
    stroke(g, [[X(k, w.points[0]), Y[k]], [X(k, w.points.at(-1)), Y[k]]], "rgba(38,16,28,.22)", 1.4);
    w.points.forEach((p, i) => {
      const x = X(k, p);
      const next = w.points[i + 1] ?? w.points[i - 1] ?? p;
      const r = w.open ? clamp(Math.abs(X(k, next) - x) * 0.4, 0.8, wide * 4 > 9 ? 9 : wide * 4) : wide;
      const over = o.over && o.over.x === x && o.over.y === Y[k];
      dot(g, x, Y[k], r * (over ? 1.35 : 1), over ? GOLD : LIGHT, r > 2.5 ? INK : null);
      if (r <= 2.5) dot(g, x, Y[k], r, INK);
      if (!w.open || r > 1.6) o.spots.push({ x, y: Y[k], r: small ? 34 : 44, flat: 0.75, act: () => press(game, k, p, performance.now()) });
    });
    word(g, w.name, b.x, Y[k] + (k ? (small ? 38 : 54) : small ? -26 : -38), size * 0.95, INK, "left");
  });
  game.picks.forEach((q, i) => {
    q.points.forEach((p, k) => {
      const mine = k === q.side;
      if (!mine && i === n - 1 && fade < 0.9) return;
      chip(g, X(k, p), Y[k], chipR, String(i + 1), mine);
    });
  });
  if (game.end === "you") {
    const { side, p } = game.lost;
    chip(g, X(side, p), Y[side], chipR, String(n + 1), true);
    const q = gaps(game).find((v) => before(v.from[side], p) && before(p, v.to[side]));
    const other = 1 - side;
    const edge = (v, f) => (v[1] === game.worlds[other].walls[0][1] && f < 0 ? b.x - 6 : like(v, game.worlds[other].walls[1]) ? b.x + b.w + 6 : X(other, v));
    const x = (edge(q.from[other], -1) + edge(q.to[other], 1)) / 2;
    word(g, "?", x, Y[other] + (small ? 9 : 13), small ? 26 : 38, PAGE, "center", 600);
  }
  const said =
    game.end === "you"
      ? ["The page has no answer.", "You have told them apart."]
      : game.end === "page"
        ? [`The page has answered ${["", "once", "twice", "three times", "four times", "five times"][game.rounds]}.`, "You could not tell them apart."]
        : n
          ? [`Round ${n + 1} of ${game.rounds}. Your move.`]
          : [`${game.rounds} rounds. You begin.`];
  const y = b.y + b.h * 0.84;
  said.forEach((s, i) => word(g, s, b.x + b.w / 2, y + i * size * 1.35, size * 1.15, game.end === "you" ? INK : game.end ? PAGE : INK, "center", i || !game.end ? 400 : 600));
  if (!n && !game.end) hint(g, "game", "Press a point", b.x + b.w / 2, (Y[0] + Y[1]) / 2 + 6, 1, INK, `600 ${size}px ${FACE}`);
};

/** One row, and one sentence: the reader presses a point, and the page finds one further to the right. */
const single = (pen, b, t) => {
  const { g, o, small, size } = pen;
  const n = 7;
  const y = b.y + b.h * 0.5;
  const X = (i) => b.x + 26 + ((b.w - 52) * i) / (n - 1);
  word(g, "for every point", b.x + b.w / 2, b.y + b.h * 0.2, size * 1.25, INK, "center", 600);
  word(g, "there is a point further to the right", b.x + b.w / 2, b.y + b.h * 0.2 + size * 1.7, size * 1.25, PAGE, "center", 600);
  stroke(g, [[X(0), y], [X(n - 1), y]], "rgba(38,16,28,.22)", 1.4);
  const r = small ? 9 : 13;
  for (let i = 0; i < n; i++) {
    dot(g, X(i), y, r, o.over?.x === X(i) ? GOLD : LIGHT, INK);
    o.spots.push({ x: X(i), y, r: 40, act: () => (o.one = i) });
  }
  const i = o.one ?? (t > 0.5 ? n - 1 : null);
  if (i === null) {
    hint(g, "one", "Press a point", b.x + b.w / 2, y + 50, 1, INK, `600 ${size}px ${FACE}`);
    return;
  }
  chip(g, X(i), y, r * 1.45, "x", true);
  if (i < n - 1) {
    chip(g, X(i + 1), y, r * 1.45, "y", false);
    word(g, "The page has an answer.", b.x + b.w / 2, b.y + b.h * 0.76, size * 1.15, PAGE);
  } else word(g, "No answer. The sentence is false here.", b.x + b.w / 2, b.y + b.h * 0.76, size * 1.15, INK, "center", 600);
};

const LOW = 0.02;
const HIGH = 3.98;
const dense = (pen, b) => {
  const { g, o, small, size } = pen;
  const Y = [b.y + b.h * 0.32, b.y + b.h * 0.62];
  const X = (v) => b.x + (b.w * v) / 4;
  stroke(g, [[b.x, Y[0]], [b.x + b.w, Y[0]]], INK, 5);
  stroke(g, [[b.x, Y[1]], [b.x + b.w, Y[1]]], INK, 5);
  for (const [v, name] of HOLES) {
    stroke(g, [[X(v) - 2, Y[1]], [X(v) + 2, Y[1]]], BACK, 9);
    if (name) word(g, name, X(v) - (small ? 12 : 18), Y[1] - (small ? 14 : 20), size * 0.95);
  }
  for (let i = 0; i <= 4; i++) for (const y of Y) stroke(g, [[X(i), y - 8], [X(i), y + 8]], INK, 2);
  word(g, "all numbers of the line", b.x, Y[0] - (small ? 40 : 58), size, INK, "left");
  word(g, "only the fractions", b.x, Y[1] + (small ? 50 : 72), size, INK, "left");
  const put = (side, x) => {
    if (o.line.length >= 8) o.line = [];
    let v = clamp(((x - b.x) / b.w) * 4, LOW, HIGH);
    const around = (k, u) => {
      const own = [...o.line].sort((p, q) => p[k] - q[k]);
      const up = own.find((q) => q[k] > u);
      const down = own.filter((q) => q[k] < u).at(-1);
      return [down?.[1 - k] ?? 0, up?.[1 - k] ?? 4];
    };
    const reach = 9 / b.w;
    if (!side) {
      const hole = HOLES.find((q) => q[1] && Math.abs(q[0] - v) < reach * 4);
      if (hole) v = hole[0];
      if (o.line.some((q) => Math.abs(q[0] - v) < 1e-9)) return;
      const [lo, hi] = around(0, v);
      const [a, z] = [Math.max(lo, v - 0.03), Math.min(hi, v + 0.03)];
      const [n, d] = a < z ? simple(a, z) : simple(lo, hi);
      o.line.push(Object.assign([v, n / d], { names: [hole ? hole[1] : v.toFixed(3), d === 1 ? String(n) : `${n}/${d}`], side }));
    } else {
      const [n, d] = simple(v - reach * 2, v + reach * 2);
      v = n / d;
      if (o.line.some((q) => Math.abs(q[1] - v) < 1e-9)) return;
      const [lo, hi] = around(1, v);
      const u = v > lo && v < hi ? v : (lo + hi) / 2;
      const name = d === 1 ? String(n) : `${n}/${d}`;
      o.line.push(Object.assign([u, v], { names: [u === v ? name : u.toFixed(3), name], side }));
    }
  };
  for (const k of [0, 1]) o.spots.push({ x: b.x + b.w / 2, y: Y[k], r: b.w * 2, flat: (b.w * 2) / (b.h * 0.14), act: (x) => put(k, x) });
  const r = small ? 10 : 14;
  o.line.forEach((q, i) => {
    stroke(g, [[X(q[0]), Y[0]], [X(q[1]), Y[1]]], INK, 1.5);
    [0, 1].forEach((k) => {
      chip(g, X(q[k]), Y[k], r, String(i + 1), k === q.side);
      const level = i % 2 ? 0 : 1;
      word(g, q.names[k], X(q[k]), Y[k] + (k ? r + 14 + level * 15 : -r - 6 - level * 15), small ? 12 : 16, k === q.side ? INK : PAGE, "center", 600);
    });
  });
  const y = b.y + b.h * 0.92;
  if (o.line.length) word(g, `${o.line.length} round${o.line.length > 1 ? "s" : ""}, and an answer each time`, b.x + b.w / 2, y, size, PAGE);
  else hint(g, "line", "Press a place on one of the lines", b.x + b.w / 2, y, 1, INK, `600 ${size}px ${FACE}`);
};

const chance = (pen, b) => {
  const { g, o, small, size } = pen;
  const { points, joined, wishes } = o.graph;
  const s = Math.min(b.w / 2, b.h * 0.42) - 12;
  const at = ([u, v]) => [b.x + b.w / 2 + s * u, b.y + b.h * 0.43 + s * v];
  g.strokeStyle = "rgba(38,16,28,.10)";
  g.lineWidth = 1;
  g.beginPath();
  points.forEach((p, i) => {
    for (let j = 0; j < i; j++)
      if (joined[i][j]) {
        g.moveTo(...at(p));
        g.lineTo(...at(points[j]));
      }
  });
  g.stroke();
  const good = points.map((_, i) => wishes.size > 0 && !wishes.has(i) && [...wishes].every(([k, want]) => joined[i][k] === want));
  good.forEach((yes, i) => {
    if (yes) for (const [k, want] of wishes) if (want) stroke(g, [at(points[i]), at(points[k])], GOLD, 2.5);
  });
  const r = small ? 7 : 10;
  points.forEach((p, i) => {
    const [x, y] = at(p);
    dot(g, x, y, good[i] ? r * 1.25 : r, good[i] ? GOLD : o.over?.x === x && o.over?.y === y ? LIGHT : BACK, INK);
    if (wishes.has(i)) {
      const want = wishes.get(i);
      dot(g, x, y, r * 1.6, want ? INK : LIGHT, INK);
      if (!want) stroke(g, [[x - r, y + r], [x + r, y - r]], INK, 2.5);
    }
    o.spots.push({
      x,
      y,
      r: small ? 24 : 30,
      act: () => {
        if (!wishes.has(i)) wishes.set(i, true);
        else if (wishes.get(i)) wishes.set(i, false);
        else wishes.delete(i);
      },
    });
  });
  const n = good.filter(Boolean).length;
  const y = b.y + b.h * 0.93;
  if (!wishes.size) hint(g, "graph", "Press a point, then another", b.x + b.w / 2, y, 1, INK, `600 ${size}px ${FACE}`);
  else {
    const sign = [...wishes.values()].map((v) => (v ? "joined" : "not joined")).join(", ");
    word(g, wishes.size < 5 ? sign : `${wishes.size} wishes`, b.x + b.w / 2, y, size);
    word(g, n ? `${n} point${n > 1 ? "s" : ""} will do` : "nobody: more points are needed", b.x + b.w / 2, y + size * 1.35, size * 1.05, PAGE, "center", 600);
  }
};
