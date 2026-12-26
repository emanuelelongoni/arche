// A ball, a ring and a double ring of triangles. One can turn them, raise mountains, pull corners, and count in four ways.
import { clamp, ease, hint, mix, past, still, used } from "./engine.js";

const BACK = "#F08A4B";
const INK = "#1D0F2B";
const PLUS = "#7A0B3E";
const MINUS = "#0A4C78";
const CREAM = "#FFF1DC";
const GOLD = "#FFD23F";
const FACE = "Literata, serif";
const TAU = 2 * Math.PI;
const add = (a, b, t = 1) => [a[0] + t * b[0], a[1] + t * b[1], a[2] + t * b[2]];
const dot = (a, b) => a[0] * b[0] + a[1] * b[1] + a[2] * b[2];
const cross = (a, b) => [a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0]];
const unit = (a) => {
  const l = Math.hypot(...a) || 1;
  return a.map((x) => x / l);
};

// ── Surfaces of triangles ────────────────────────────────────────────────────────────────────
/** Turns all triangles so that they are seen from outside in one sense, and notes what lies beside what. */
const surface = (v, f) => {
  const key = (a, b) => (a < b ? `${a},${b}` : `${b},${a}`);
  const at = new Map();
  f.forEach((t, i) => t.forEach((a, k) => {
    const e = key(a, t[(k + 1) % 3]);
    at.set(e, [...(at.get(e) ?? []), i]);
  }));
  const seen = new Set([0]);
  for (const i of seen)
    f[i].forEach((a, k) => {
      const b = f[i][(k + 1) % 3];
      const j = at.get(key(a, b)).find((x) => x !== i);
      if (seen.has(j)) return;
      const t = f[j];
      if (t[(t.indexOf(a) + 1) % 3] === b) t.reverse();
      seen.add(j);
    });
  if (f.reduce((s, [a, b, c]) => s + dot(v[a], cross(v[b], v[c])), 0) < 0) f.forEach((t) => t.reverse());
  const edges = [...at].map(([e, sides]) => ({ ends: e.split(",").map(Number), sides }));
  // Round each corner, in order.
  const round = v.map(() => []);
  const next = v.map(() => new Map());
  f.forEach((t, i) => t.forEach((a, k) => next[a].set(t[(k + 1) % 3], [t[(k + 2) % 3], i])));
  next.forEach((m, a) => {
    const first = [...m.keys()][0];
    let b = first;
    do {
      const [c, i] = m.get(b);
      round[a].push({ to: b, face: i });
      b = c;
    } while (b !== first && round[a].length < 40);
  });
  const normal = v.map((_, a) => unit(round[a].reduce((s, { face }) => {
    const [x, y, z] = f[face].map((q) => v[q]);
    return add(s, cross(add(y, x, -1), add(z, x, -1)));
  }, [0, 0, 0])));
  return { v, f, edges, round, normal };
};
const ball = (n) => {
  const t = (1 + Math.sqrt(5)) / 2;
  const c = [[-1, t, 0], [1, t, 0], [-1, -t, 0], [1, -t, 0], [0, -1, t], [0, 1, t], [0, -1, -t], [0, 1, -t], [t, 0, -1], [t, 0, 1], [-t, 0, -1], [-t, 0, 1]];
  const s = [[0, 11, 5], [0, 5, 1], [0, 1, 7], [0, 7, 10], [0, 10, 11], [1, 5, 9], [5, 11, 4], [11, 10, 2], [10, 7, 6], [7, 1, 8], [3, 9, 4], [3, 4, 2], [3, 2, 6], [3, 6, 8], [3, 8, 9], [4, 9, 5], [2, 4, 11], [6, 2, 10], [8, 6, 7], [9, 8, 1]];
  const v = [];
  const f = [];
  const name = new Map();
  const put = (p) => {
    const q = unit(p);
    const k = q.map((x) => Math.round(x * 1e5)).join();
    if (!name.has(k)) name.set(k, v.push(q) - 1);
    return name.get(k);
  };
  for (const [a, b, d] of s) {
    const at = (i, j) => put([0, 1, 2].map((k) => (c[a][k] * (n - i - j) + c[b][k] * i + c[d][k] * j) / n));
    for (let i = 0; i < n; i++)
      for (let j = 0; j < n - i; j++) {
        f.push([at(i, j), at(i + 1, j), at(i, j + 1)]);
        if (i + j < n - 1) f.push([at(i + 1, j), at(i + 1, j + 1), at(i, j + 1)]);
      }
  }
  return surface(v, f);
};
const tube = (n, m, R, r, x = 0, turn = 0) => {
  const v = [];
  const f = [];
  const id = (i, j) => ((i + n) % n) * m + ((j + m) % m);
  for (let i = 0; i < n; i++)
    for (let j = 0; j < m; j++) {
      const [a, b] = [(TAU * i) / n + turn, (TAU * j) / m];
      v.push([x + (R + r * Math.cos(b)) * Math.cos(a), (R + r * Math.cos(b)) * Math.sin(a), r * Math.sin(b)]);
      f.push([id(i, j), id(i + 1, j), id(i + 1, j + 1)], [id(i, j), id(i + 1, j + 1), id(i, j + 1)]);
    }
  return { v, f, n, m };
};
const ring = (n, m, R = 0.8, r = 0.36) => {
  const t = tube(n, m, R, r);
  return Object.assign(surface(t.v, t.f), { n, m });
};
/** Two rings. One corner is taken out of each with the triangles round it, and the two holes are joined. */
const double = (n, m, R = 0.47, r = 0.225) => {
  const d = R + r + 0.06;
  const [p, q] = [tube(n, m, R, r, -d), tube(n, m, R, r, d, Math.PI)];
  const hole = (t) => {
    const s = surface(t.v, t.f.map((x) => [...x]));
    return s.round[0].map((e) => e.to);
  };
  const [a, b0] = [hole(p), hole(q)];
  const N = p.v.length;
  const v = [...p.v, ...q.v];
  let best = null;
  for (const b of [b0, [...b0].reverse()])
    for (let k = 0; k < b.length; k++) {
      const c = [...b.slice(k), ...b.slice(0, k)];
      const s = a.reduce((w, x, i) => w + Math.hypot(...add(v[x], v[N + c[i]], -1)), 0);
      if (!best || s < best.s - 1e-9) best = { s, c };
    }
  const f = [...p.f.filter((t) => !t.includes(0)), ...q.f.filter((t) => !t.includes(0)).map((t) => t.map((x) => x + N))];
  const cut = f.length;
  a.forEach((x, i) => {
    const y = a[(i + 1) % a.length];
    const [z, w] = [N + best.c[i], N + best.c[(i + 1) % a.length]];
    f.push([x, y, w], [x, w, z]);
  });
  const name = new Map(v.map((_, i) => i).filter((i) => i && i !== N).map((i, k) => [i, k]));
  let w = [...name.keys()].map((i) => v[i]);
  const g = f.map((t) => t.map((i) => name.get(i)));
  // The neck is made smooth.
  const s = surface(w, g.map((t) => [...t]));
  for (let k = 0; k < 4; k++)
    w = w.map((x, i) => {
      const e = Math.exp(-((x[0] / 0.2) ** 2)) * 0.6;
      const c = s.round[i].reduce((y, t) => add(y, w[t.to], 1 / s.round[i].length), [0, 0, 0]);
      return add(x, add(c, x, -1), e);
    });
  return Object.assign(surface(w, g), { neck: cut });
};
const cube = () => {
  const v = [...Array(8).keys()].map((i) => [i & 1 ? 0.66 : -0.66, i & 2 ? 0.66 : -0.66, i & 4 ? 0.66 : -0.66]);
  const q = [[0, 1, 3, 2], [4, 5, 7, 6], [0, 1, 5, 4], [2, 3, 7, 6], [0, 2, 6, 4], [1, 3, 7, 5]];
  return surface(v, q.flatMap(([a, b, c, d]) => [[a, b, c], [a, c, d]]));
};
const SHAPES = {
  ball: { fine: () => ball(8), cells: () => ball(4), rough: cube, wide: 1.28 },
  ring: { fine: () => ring(40, 16), cells: () => ring(20, 9), rough: () => ring(6, 4), wide: 1.36 },
  double: { fine: () => double(28, 12), cells: () => double(14, 8), rough: () => double(6, 4), wide: 1.62 },
};
const stock = {};
export const shape = (kind, level) => (stock[kind + level] ??= SHAPES[kind][level]());

// ── The four ways to count ───────────────────────────────────────────────────────────────────
/** What is left at each corner if a triangle takes its half from the corner of middle height. */
/** Whether corner b is higher than corner a. Of two equally high ones the later counts as higher. */
export const above = (h, b, a) => h[b] > h[a] || (h[b] === h[a] && b > a);
export const byHeight = (s, h) =>
  s.round.map((r, a) => {
    const up = r.map((e) => above(h, e.to, a));
    const turns = up.filter((u, i) => u !== up[(i + 1) % up.length]).length;
    return { k: 1 - turns / 2, turns, top: turns === 0 && !up[0] };
  });
/** What is missing at each corner to a full turn, in degrees. */
export const byAngle = (s, v) => {
  const miss = v.map(() => 360);
  for (const t of s.f)
    t.forEach((a, k) => {
      const [x, y] = [unit(add(v[t[(k + 1) % 3]], v[a], -1)), unit(add(v[t[(k + 2) % 3]], v[a], -1))];
      miss[a] -= (Math.acos(clamp(dot(x, y), -1, 1)) * 180) / Math.PI;
    });
  return miss;
};
export const equally = (s) => s.round.map((r) => 6 - r.length);
/** Pairs of a corner with an edge and of an edge with a triangle; what stays alone is calm. */
export const wind = (s, round) => {
  const edge = new Map(s.edges.map((e, i) => [e.ends.join(), i]));
  const find = (a, b) => edge.get(a < b ? `${a},${b}` : `${b},${a}`);
  const corners = s.v.map(() => -1);
  const faces = s.f.map(() => -1);
  if (round && s.n) {
    const { n, m } = s;
    const id = (i, j) => (i % n) * m + (j % m);
    for (let i = 0; i < n; i++)
      for (let j = 0; j < m; j++) {
        const t = (...c) => s.f.findIndex((x) => c.every((y) => x.includes(y)));
        const [a, b, c, d] = [id(i, j), id(i + 1, j), id(i + 1, j + 1), id(i, j + 1)];
        corners[a] = find(a, b);
        faces[t(a, c, d)] = find(a, d);
        faces[t(a, b, c)] = find(a, c);
      }
    return { corners, faces, calm: { corners: [], edges: [], faces: [] }, loops: [] };
  }
  const busy = new Set();
  const parent = new Map([[0, null]]);
  for (const a of parent.keys())
    for (const { to } of s.round[a]) {
      if (parent.has(to)) continue;
      parent.set(to, a);
      busy.add((corners[to] = find(a, to)));
    }
  // The triangle farthest from the calm corner is where the second tree begins.
  const far = s.f.map((t, i) => [Math.hypot(...add(s.v[t[0]], s.v[0], -1)), i]).sort((x, y) => y[0] - x[0])[0][1];
  const seen = new Set([far]);
  for (const i of seen)
    s.f[i].forEach((a, k) => {
      const e = find(a, s.f[i][(k + 1) % 3]);
      const j = s.edges[e].sides.find((x) => x !== i);
      if (busy.has(e) || seen.has(j)) return;
      seen.add(j);
      busy.add((faces[j] = e));
    });
  const left = s.edges.map((_, i) => i).filter((i) => !busy.has(i));
  const home = (a) => {
    const way = [a];
    while (parent.get(way.at(-1)) !== null) way.push(parent.get(way.at(-1)));
    return way;
  };
  const loops = left.map((e) => {
    const [p, q] = s.edges[e].ends.map(home);
    while (p.length > 1 && q.length > 1 && p.at(-2) === q.at(-2)) [p, q].forEach((w) => w.pop());
    return [...p.reverse(), ...q];
  });
  return { corners, faces, calm: { corners: [0], edges: left, faces: [far] }, loops };
};

const GROUND = [[-0.09, "#2B7C9E"], [0, "#58B3C4"], [0.035, "#F2DDA4"], [0.13, "#8DBB62"], [0.23, "#A98255"], [9, "#FDF8EE"]];
const rgb = (c) => [1, 3, 5].map((i) => parseInt(c.slice(i, i + 2), 16));
const shade = (c, l) => `rgb(${rgb(c).map((x) => Math.round(clamp(x * l, 0, 255))).join()})`;

export default {
  setup() {
    const o = this;
    Object.assign(o, {
      kind: "ball", mode: 1, yaw: 0.5, pitch: 0.42, spin: still ? 0 : 0.0016, held: null, spots: [], k: 0,
      hills: {}, pulled: {}, pick: {}, winds: {}, heights: {}, been: new Set(),
    });
    for (const k of Object.keys(SHAPES)) o.hills[k] = o.land(k);
    const act = {
      raise: () => (o.mode = 1),
      dig: () => (o.mode = -1),
      anew: () => Object.assign(o.hills, { [o.kind]: o.land(o.kind) }) && (o.pick = {}),
      ...Object.fromEntries(Object.keys(SHAPES).map((k) => [k, () => Object.assign(o, { kind: k, born: performance.now() })])),
    };
    o.el.addEventListener("click", (e) => act[e.target.closest?.("[data-do]")?.dataset.do]?.());
    const at = (e) => {
      const r = o.cv.getBoundingClientRect();
      return [e.clientX - r.left, e.clientY - r.top];
    };
    o.cv.addEventListener("pointerdown", (e) => {
      const q = at(e);
      const s = o.spots.map((x) => ({ x, d: Math.hypot(q[0] - x.x, q[1] - x.y) })).filter((x) => x.d < x.x.r).sort((a, b) => a.d - b.d)[0]?.x;
      o.held = { q, last: q, s: s?.move ? s : null, tap: s, far: 0 };
      o.spin = 0;
      used[`halves${o.k}`] = 1;
      o.cv.setPointerCapture(e.pointerId);
      e.preventDefault();
    });
    o.cv.addEventListener("pointermove", (e) => {
      const h = o.held;
      if (!h) return (o.cv.style.cursor = "grab");
      const q = at(e);
      const d = [q[0] - h.last[0], q[1] - h.last[1]];
      h.far = Math.max(h.far, Math.hypot(q[0] - h.q[0], q[1] - h.q[1]));
      h.last = q;
      if (h.s) return h.s.move(d);
      if (h.far < 5) return undefined;
      o.yaw += d[0] * 0.009;
      o.pitch = clamp(o.pitch + d[1] * 0.009, -1.5, 1.5);
      return undefined;
    });
    o.cv.addEventListener("pointerup", () => {
      if (o.held && o.held.far < 6) o.held.tap?.act?.();
      o.held = null;
    });
    o.cv.addEventListener("pointercancel", () => (o.held = null));
    o.cv.addEventListener("touchstart", (e) => {
      if (o.held) e.preventDefault();
    }, { passive: false });
  },

  /** A few hills and hollows at random. */
  land(kind) {
    const s = shape(kind, "fine");
    const w = { ball: 0.5, ring: 0.34, double: 0.25 }[kind];
    return [...Array(9).keys()].map((i) => ({ at: s.v[Math.floor(Math.random() * s.v.length)], a: (i % 3 ? 1 : -1) * w * (0.24 + 0.3 * Math.random()), w: w * (0.8 + 0.6 * Math.random()), t: 0 }));
  },
  ground(kind, level) {
    const s = shape(kind, level);
    const top = { ball: 0.3, ring: 0.17, double: 0.11 }[kind];
    const now = performance.now();
    return s.v.map((p, i) => {
      let h = 0.03 * (0.5 * p[0] + 0.8 * p[1] + 0.3 * p[2]) + i * 1e-9;
      for (const b of this.hills[kind]) {
        const d = add(p, b.at, -1);
        h += b.a * (still ? 1 : ease(clamp((now - b.t) / 500))) * Math.exp(-dot(d, d) / b.w ** 2);
      }
      return top * Math.tanh(h / top);
    });
  },

  draw(p) {
    const o = this;
    const g = o.cv.getContext("2d");
    const scale = o.cv.width / o.w;
    g.setTransform(scale, 0, 0, scale, 0, 0);
    g.fillStyle = BACK;
    g.fillRect(0, 0, o.w, o.h);
    o.k = clamp(Math.round(p), 0, 7);
    if (!o.held) o.yaw += o.spin;
    for (const [k, kind] of [[6, "double"], [7, "ring"]])
      if (o.k === k && !o.been.has(k)) {
        o.been.add(k);
        o.kind = kind;
      }
    o.spots = [];
    const small = o.narrow;
    const px = small ? 15 : 20;
    const pen = { g, o, small, px, b: o.r, now: performance.now() };
    g.save();
    g.globalAlpha = clamp(1.6 - 2.6 * Math.abs(p - o.k));
    [planet, plain, middle, angles, countries, blow, plain, behind][o.k](pen);
    g.restore();
  },
};

// ── Drawing ──────────────────────────────────────────────────────────────────────────────────
const word = (g, text, x, y, px, colour = INK, align = "center", weight = 600) => {
  g.font = `${weight} ${px}px ${FACE}`;
  g.textAlign = align;
  g.fillStyle = colour;
  g.fillText(text, x, y);
};
const disc = (g, x, y, r, colour, rim = null, w = 2) => {
  g.beginPath();
  g.arc(x, y, r, 0, TAU);
  g.fillStyle = colour;
  g.fill();
  if (!rim) return;
  g.strokeStyle = rim;
  g.lineWidth = w;
  g.stroke();
};
const stroke = (g, points, colour, w) => {
  g.beginPath();
  points.forEach((q, i) => (i ? g.lineTo(q[0], q[1]) : g.moveTo(q[0], q[1])));
  g.strokeStyle = colour;
  g.lineWidth = w;
  g.stroke();
};
/** Where the points of a surface stand on the screen, which triangles are seen, and how light they are. */
const look = (pen, s, v) => {
  const { o, b, px } = pen;
  const H = b.h - px * 3.6;
  const wide = SHAPES[o.kind].wide;
  const u = Math.min(b.w / 2 / wide, H / 2 / (o.kind === "double" ? 1.05 : wide));
  const c = [b.x + b.w / 2, b.y + H / 2];
  const [cy, sy, cp, sp] = [Math.cos(o.yaw), Math.sin(o.yaw), Math.cos(o.pitch), Math.sin(o.pitch)];
  // The rings lie so that one looks at them from above and can see through.
  const turn = o.kind === "ball" ? ([x, y, z]) => [x * cy + z * sy, y, z * cy - x * sy] : ([x, y, z]) => [x * cy - y * sy, z, -(x * sy + y * cy)];
  const see = (p) => {
    const [x, y, z] = turn(p);
    const e = o.kind === "ball" ? 0 : 0.35;
    const [q, r] = [cp * Math.cos(e) - sp * Math.sin(e), sp * Math.cos(e) + cp * Math.sin(e)];
    return [x, y * q - z * r, y * r + z * q];
  };
  const at = v.map((p) => {
    const [x, y, z] = see(p);
    const f = (u * 5) / (5 - z);
    return [c[0] + x * f, c[1] - y * f, z];
  });
  const front = [];
  s.f.forEach((t, i) => {
    const [a, d, e] = t.map((q) => at[q]);
    if ((d[0] - a[0]) * (e[1] - a[1]) - (d[1] - a[1]) * (e[0] - a[0]) >= 0) return;
    const [x, y, z] = t.map((q) => see(v[q]));
    const n = unit(cross(add(y, x, -1), add(z, x, -1)));
    front.push({ i, z: a[2] + d[2] + e[2], light: 0.62 + 0.48 * Math.max(0, dot(n, [-0.42, 0.62, 0.66])) });
  });
  front.sort((x, y) => x.z - y.z);
  const shown = new Set(front.flatMap((q) => s.f[q.i]));
  /** Whether a point of the screen at the depth z is hidden by a triangle. */
  const hidden = ([x, y, z]) =>
    front.some(({ i }) => {
      const [a, d, e] = s.f[i].map((q) => at[q]);
      const w = (d[0] - a[0]) * (e[1] - a[1]) - (d[1] - a[1]) * (e[0] - a[0]);
      const l = ((d[0] - x) * (e[1] - y) - (d[1] - y) * (e[0] - x)) / w;
      const m = ((e[0] - x) * (a[1] - y) - (e[1] - y) * (a[0] - x)) / w;
      const n = 1 - l - m;
      return l > 0 && m > 0 && n > 0 && l * a[2] + m * d[2] + n * e[2] > z + 0.06;
    });
  return { at, front, shown, hidden, u, line: (i) => b.y + H + px * (1.2 + 1.45 * i), mid: (l) => [0, 1, 2].map((k) => l.reduce((n, q) => n + at[q][k], 0) / l.length) };
};
const paint = (pen, s, l, colour, rim = 0) => {
  const { g } = pen;
  g.lineJoin = "round";
  for (const { i, light } of l.front) {
    const [a, b, c] = s.f[i].map((q) => l.at[q]);
    g.beginPath();
    g.moveTo(a[0], a[1]);
    g.lineTo(b[0], b[1]);
    g.lineTo(c[0], c[1]);
    g.closePath();
    const f = shade(colour(i), light);
    g.fillStyle = f;
    g.fill();
    g.strokeStyle = rim ? "rgba(29,15,43,.55)" : f;
    g.lineWidth = rim || 0.8;
    g.stroke();
  }
};
const tip = (pen, text) => hint(pen.g, `halves${pen.o.k}`, text, pen.b.x + pen.b.w / 2, pen.b.y - pen.px * 0.2, 1, INK, `600 ${pen.px}px ${FACE}`);
const say = (n) => String(n).replace("-", "−");
const foot = (pen, l, text, sum) => {
  const { g, b, px } = pen;
  const x = b.x + b.w / 2;
  word(g, text, x, l.line(0), px * 0.98, INK, "center", 400);
  word(g, sum, x, l.line(1.05), px * 1.25);
};
const lift = (s, h) => s.v.map((p, i) => add(p, s.normal[i], h[i]));
const heightColour = (s, h) => (i) => {
  const m = s.f[i].reduce((n, q) => n + h[q], 0) / 3;
  return GROUND.find(([t]) => m <= t)[1];
};
const signs = (pen, s, l, ks) => {
  const { g, small } = pen;
  const r = small ? 6 : 9;
  ks.forEach(({ k, top }, i) => {
    if (!k || !l.shown.has(i) || l.hidden(l.at[i])) return;
    const [x, y] = l.at[i];
    if (k > 0) {
      const d = top ? -1 : 1;
      g.beginPath();
      g.moveTo(x, y + d * r * 1.15);
      g.lineTo(x - r, y - d * r * 0.75);
      g.lineTo(x + r, y - d * r * 0.75);
      g.closePath();
      g.fillStyle = top ? PLUS : GOLD;
      g.fill();
      g.strokeStyle = top ? "#fff" : INK;
      g.lineWidth = 1.6;
      g.stroke();
      return;
    }
    for (const [c, w] of [["#fff", r * 0.95], [INK, r * 0.45]]) {
      stroke(g, [[x - r * 0.8, y - r * 0.8], [x + r * 0.8, y + r * 0.8]], c, w);
      stroke(g, [[x + r * 0.8, y - r * 0.8], [x - r * 0.8, y + r * 0.8]], c, w);
    }
  });
};
const tally = (ks) => ({
  peaks: ks.filter((q) => q.k === 1 && q.top).length,
  passes: ks.reduce((n, q) => n + (q.k < 0 ? -q.k : 0), 0),
  hollows: ks.filter((q) => q.k === 1 && !q.top).length,
});
const counted = (pen, l, ks) => {
  const { peaks, passes, hollows } = tally(ks);
  foot(pen, l, `${peaks} peaks ▲   ${passes} passes ✕   ${hollows} hollows ▼`, `${peaks} − ${passes} + ${hollows} = ${say(peaks - passes + hollows)}`);
};

const planet = (pen) => {
  const { o } = pen;
  const s = shape(o.kind, "fine");
  const h = o.ground(o.kind, "fine");
  const l = look(pen, s, lift(s, h));
  paint(pen, s, l, heightColour(s, h));
  const ks = byHeight(s, h);
  signs(pen, s, l, ks);
  counted(pen, l, ks);
  const w = { ball: 0.3, ring: 0.2, double: 0.14 }[o.kind];
  for (const i of l.shown) o.spots.push({ x: l.at[i][0], y: l.at[i][1], r: 26 - 6 * l.at[i][2], act: () => o.hills[o.kind].push({ at: s.v[i], a: o.mode * w * 0.62, w, t: performance.now() }) });
  tip(pen, "Drag to turn, press to raise land");
};

const plain = (pen) => {
  const { g, o, small, now } = pen;
  const s = shape(o.kind, "cells");
  const l = look(pen, s, s.v);
  const handle = o.k === 6;
  paint(pen, s, l, (i) => (handle && s.neck && i >= s.neck ? GOLD : CREAM), 1);
  // The half of each triangle goes out to its three corners.
  if (!handle && past(o, "share") > 0) {
    const t = still ? 0.6 : (now / 1800) % 1;
    for (const { i } of l.front) {
      const m = l.mid(s.f[i]);
      for (const q of s.f[i]) disc(g, mix(m[0], l.at[q][0], t), mix(m[1], l.at[q][1], t), small ? 1.4 : 2.1, PLUS);
    }
  }
  const [V, E, F] = [s.v.length, s.edges.length, s.f.length];
  if (handle) {
    const n = { ball: 0, ring: 1, double: 2 }[o.kind];
    foot(pen, l, `${["no handle", "one handle", "two handles"][n]}`, `2 − 2 · ${n} = ${say(2 - 2 * n)}`);
  } else foot(pen, l, `${V} corners, ${E} edges, ${F} triangles`, `${V} − ${E} + ${F} = ${say(V - E + F)}`);
  tip(pen, "Drag to turn");
};

const middle = (pen) => {
  const { g, o, small } = pen;
  const s = shape(o.kind, "cells");
  const h = o.ground(o.kind, "cells");
  const l = look(pen, s, lift(s, h));
  const ks = byHeight(s, h);
  const pick = (o.pick[o.kind] ??= Math.max(0, ks.findIndex((q, i) => q.k === -1 && l.shown.has(i))));
  const mine = new Set(s.round[pick].filter((e) => {
    const [a, b] = s.f[e.face].filter((q) => q !== pick);
    return above(h, a, pick) !== above(h, b, pick);
  }).map((e) => e.face));
  const land = heightColour(s, h);
  paint(pen, s, l, (i) => (mine.has(i) ? GOLD : land(i)), 0.8);
  signs(pen, s, l, ks.map((q, i) => (i === pick ? { k: 0 } : q)));
  if (l.shown.has(pick) && !l.hidden(l.at[pick])) {
    const ring = s.round[pick].map((e) => l.at[e.to]);
    stroke(g, [...ring, ring[0]], INK, small ? 2 : 3);
    for (const { to } of s.round[pick]) disc(g, l.at[to][0], l.at[to][1], small ? 5 : 7.5, above(h, to, pick) ? "#fff" : INK, INK, 2);
    disc(g, l.at[pick][0], l.at[pick][1], small ? 7 : 10, PLUS, "#fff", 2.5);
  }
  const { peaks, passes, hollows } = tally(ks);
  const { k, turns, top } = ks[pick];
  foot(pen, l, `here ${turns} changes: ${k === 1 ? (top ? "a peak" : "a hollow") : k ? (k < -1 ? "more than a pass" : "a pass") : "a slope"}, ${say(k)}   (white: higher)`, `${peaks} − ${passes} + ${hollows} = ${say(peaks - passes + hollows)}`);
  for (const i of l.shown) o.spots.push({ x: l.at[i][0], y: l.at[i][1], r: 30 - 8 * l.at[i][2], act: () => (o.pick[o.kind] = i) });
  tip(pen, "Press a corner");
};

const angles = (pen) => {
  const { g, o, small, px } = pen;
  const s = shape(o.kind, "rough");
  const v = (o.pulled[o.kind] ??= s.v.map((p) => [...p]));
  const l = look(pen, s, v);
  const miss = byAngle(s, v);
  paint(pen, s, l, () => CREAM, 1.6);
  miss.forEach((m, i) => {
    if (!l.shown.has(i) || l.hidden(l.at[i])) return;
    const [x, y] = l.at[i];
    const n = Math.round(m);
    const r = small ? 13 : 19;
    disc(g, x, y, r, n > 0 ? PLUS : n < 0 ? MINUS : INK, "#fff", 2);
    word(g, `${say(n)}°`, x, y + r * 0.3, r * 0.78, "#fff");
    o.spots.push({ x, y, r: 26, move: (d) => {
      const [c, n0] = o.kind === "ball" ? [[0, 0, 0], unit(s.v[i])] : [add(s.v[i], s.normal[i], -0.2), s.normal[i]];
      const from = l.at[i];
      const tip2 = look(pen, s, v.map((p, j) => (j === i ? add(p, n0, 0.1) : p))).at[i];
      const e = [tip2[0] - from[0], tip2[1] - from[1]];
      const t = (0.1 * (d[0] * e[0] + d[1] * e[1])) / Math.max(30, e[0] ** 2 + e[1] ** 2);
      const far = dot(add(v[i], c, -1), n0);
      v[i] = add(v[i], n0, clamp(far + t, o.kind === "ball" ? 0.6 : 0.08, o.kind === "ball" ? 1.7 : 0.5) - far);
    } });
  });
  const all = Math.round(miss.reduce((a, b) => a + b, 0));
  foot(pen, l, "missing to a full turn, at all corners together", `${say(all)}° = 360° · ${all < 0 ? `(${say(Math.round(all / 360))})` : all / 360}`);
  tip(pen, "Pull a corner");
};

const countries = (pen) => {
  const { g, o, small } = pen;
  const s = shape(o.kind, "cells");
  const l = look(pen, s, s.v);
  paint(pen, s, l, () => CREAM);
  const six = equally(s);
  const lights = new Map(l.front.map((q) => [q.i, q.light]));
  const order = [...l.shown].filter((i) => s.round[i].every((e) => lights.has(e.face))).sort((a, b) => l.at[a][2] - l.at[b][2]);
  // Countries are painted from the back to the front, together with what may lie over them.
  for (const i of order) {
    if (o.kind !== "ball" && l.hidden(l.at[i])) continue;
    const q = s.round[i].map((e) => l.mid(s.f[e.face]));
    g.beginPath();
    q.forEach((c, k) => (k ? g.lineTo(c[0], c[1]) : g.moveTo(c[0], c[1])));
    g.closePath();
    const light = s.round[i].reduce((n, e) => n + lights.get(e.face), 0) / q.length;
    g.fillStyle = shade(six[i] > 0 ? "#A3134F" : six[i] < 0 ? "#1477AE" : CREAM, light);
    g.fill();
    g.strokeStyle = INK;
    g.lineWidth = small ? 1.2 : 2;
    g.stroke();
    if (six[i] && !small) word(g, String(6 - six[i]), l.at[i][0], l.at[i][1] + 6, 17, "#fff");
  }
  const plus = six.filter((n) => n > 0).reduce((a, b) => a + b, 0);
  const minus = six.filter((n) => n < 0).reduce((a, b) => a + b, 0);
  const n = (k) => six.filter((x) => 6 - x === k).length;
  const kinds = [...new Set(six)].sort((a, b) => b - a).map((x) => `${n(6 - x)} with ${6 - x}`).join(", ");
  foot(pen, l, `neighbours: ${kinds}`, `${plus}${minus ? ` − ${-minus}` : ""} = 6 · ${plus + minus < 0 ? `(${say((plus + minus) / 6)})` : (plus + minus) / 6}`);
  tip(pen, "Drag to turn");
};

const arrows = (pen, s, l, w) => {
  const { g, small } = pen;
  const seen = new Set(l.front.map((q) => q.i));
  const size = small ? 1.3 : 2.1;
  const go = (a, b, colour) => {
    const [x, y] = [b[0] - a[0], b[1] - a[1]];
    const n = Math.hypot(x, y);
    if (n < 2) return;
    stroke(g, [a, [b[0] - (x / n) * size * 2, b[1] - (y / n) * size * 2]], colour, size);
    g.beginPath();
    g.moveTo(b[0], b[1]);
    g.lineTo(b[0] - (x / n) * size * 3.4 - (y / n) * size * 1.7, b[1] - (y / n) * size * 3.4 + (x / n) * size * 1.7);
    g.lineTo(b[0] - (x / n) * size * 3.4 + (y / n) * size * 1.7, b[1] - (y / n) * size * 3.4 - (x / n) * size * 1.7);
    g.fillStyle = colour;
    g.fill();
  };
  const deep = pen.o.kind !== "ball";
  w.corners.forEach((e, i) => {
    if (e < 0 || !l.shown.has(i) || !s.edges[e].sides.some((f) => seen.has(f)) || (deep && l.hidden(l.at[i]))) return;
    go(l.at[i], l.mid(s.edges[e].ends), PLUS);
  });
  w.faces.forEach((e, i) => {
    if (e < 0 || !seen.has(i)) return;
    const m = l.mid(s.f[i]);
    if (!deep || !l.hidden(m)) go(l.mid(s.edges[e].ends), m, MINUS);
  });
};
const calm = (pen, s, l, w) => {
  const { g, small } = pen;
  const r = small ? 7 : 11;
  const seen = new Set(l.front.map((q) => q.i));
  for (const e of w.calm.edges) {
    const q = s.edges[e].ends.map((a) => l.at[a]);
    const clear = s.edges[e].sides.some((f) => seen.has(f)) && !l.hidden(l.mid(s.edges[e].ends));
    if (clear) stroke(g, q, INK, r * 0.9);
    if (clear) stroke(g, q, GOLD, r * 0.5);
  }
  for (const i of w.calm.corners) if (l.shown.has(i) && !l.hidden(l.at[i])) disc(g, l.at[i][0], l.at[i][1], r, GOLD, INK, 3);
};
const calmFace = (w) => (i) => (w.calm.faces.includes(i) ? GOLD : CREAM);
const calmFoot = (pen, l, w) => {
  const [a, b, c] = [w.calm.corners.length, w.calm.edges.length, w.calm.faces.length];
  foot(pen, l, `calm: ${a} corner${a === 1 ? "" : "s"}, ${b} edges, ${c} triangle${c === 1 ? "" : "s"}`, `${a} − ${b} + ${c} = ${say(a - b + c)}`);
};
const blow = (pen) => {
  const { o } = pen;
  const s = shape(o.kind, "cells");
  const l = look(pen, s, s.v);
  const w = (o.winds[o.kind] ??= wind(s, true));
  paint(pen, s, l, calmFace(w), 0.5);
  arrows(pen, s, l, w);
  calm(pen, s, l, w);
  calmFoot(pen, l, w);
  tip(pen, "Drag to turn: what is golden is calm");
};
const behind = (pen) => {
  const { g, o, small } = pen;
  const s = shape(o.kind, "cells");
  const l = look(pen, s, s.v);
  const w = (o.winds[`${o.kind} trees`] ??= wind(s, false));
  paint(pen, s, l, calmFace(w), 0.5);
  w.loops.forEach((way, i) => {
    const q = [...way, way[0]].map((a) => l.at[a]);
    for (let j = 0; j + 1 < q.length; j++) {
      const back = l.hidden([0, 1, 2].map((k) => (q[j][k] + q[j + 1][k]) / 2)) || !(l.shown.has([...way, way[0]][j]) && l.shown.has([...way, way[0]][j + 1]));
      g.save();
      if (back) g.globalAlpha *= 0.28;
      stroke(g, [q[j], q[j + 1]], [PLUS, MINUS, "#2E7D32", "#6A1B9A"][i], small ? 4 : 6);
      g.restore();
    }
  });
  calm(pen, s, l, w);
  const n = w.loops.length;
  foot(pen, l, `1 piece, ${n || "no"} closed ways, 1 space inside`, `1 − ${n} + 1 = ${say(2 - n)}`);
  tip(pen, "Drag to turn");
};
