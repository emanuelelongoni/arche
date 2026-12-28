// A tiled floor and its pictures: one tile decides about all, and lines, circles and six points in perspective.
import { clamp, hint, mix, still, used } from "./engine.js";

const BACK = "#BCD9E4";
const SKY = "#E4F0F0";
const INK = "#13263A";
const CLAY = "#C4573A";
const CREAM = "#F6E7CF";
const GOLD = "#F5B81C";
const BLUE = "#1F5FA8";
const GREEN = "#2C7A4B";
const FACE = "Caslon, serif";
const TAU = 2 * Math.PI;

// ── Vectors with three coordinates: points and lines of the projective plane ─────────────────
const cross = (a, b) => [a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0]];
const dot = (a, b) => a[0] * b[0] + a[1] * b[1] + a[2] * b[2];
const times = (m, v) => m.map((r) => dot(r, v));
const flat = (v) => [v[0] / v[2], v[1] / v[2]];
const inverse = (m) => {
  const [a, b, c] = m;
  const d = dot(a, cross(b, c));
  const q = [cross(b, c), cross(c, a), cross(a, b)];
  return [0, 1, 2].map((i) => q.map((v) => v[i] / d));
};
/** The matrix that takes the corners (0,0), (1,0), (1,1), (0,1) to four points, by v₄ = v₁ + v₂ + v₃. */
const frame = (four) => {
  const basis = (p) => {
    const [u, v, w, t] = p.map((q) => [q[0], q[1], 1]);
    const col = [0, 1, 2].map((i) => [u[i], v[i], w[i]]);
    const c = times(inverse(col), t);
    return col.map((r) => r.map((x, j) => x * c[j]));
  };
  const from = basis([[0, 0], [1, 0], [1, 1], [0, 1]]);
  const to = basis(four);
  const back = inverse(from);
  const m = to.map((r) => [0, 1, 2].map((j) => r[0] * back[0][j] + r[1] * back[1][j] + r[2] * back[2][j]));
  return times(m, [0.5, 0.5, 1])[2] < 0 ? m.map((r) => r.map((x) => -x)) : m;
};
/** What lies in front of the eye has a positive last coordinate; the rest of a polygon is cut off. */
const front = (poly, eps) =>
  poly.flatMap((v, i) => {
    const w = poly[(i + 1) % poly.length];
    const out = v[2] >= eps ? [v] : [];
    if (v[2] >= eps !== w[2] >= eps) {
      const t = (eps - v[2]) / (w[2] - v[2]);
      out.push(v.map((x, k) => x + (w[k] - x) * t));
    }
    return out;
  });
const convex = (q) => {
  const s = q.map((a, i) => {
    const [b, c] = [q[(i + 1) % 4], q[(i + 2) % 4]];
    return (b[0] - a[0]) * (c[1] - b[1]) - (b[1] - a[1]) * (c[0] - b[0]);
  });
  return s.every((x) => x > 0.006) || s.every((x) => x < -0.006);
};

const VIEWS = {
  street: [[0.36, 0.86], [0.66, 0.86], [0.6, 0.64], [0.4, 0.64]],
  above: [[0.4, 0.6], [0.6, 0.6], [0.6, 0.4], [0.4, 0.4]],
  corner: [[0.5, 0.94], [0.76, 0.74], [0.53, 0.61], [0.27, 0.71]],
};
const ROADS = [
  [[0.44, 0.93], [0.72, 0.9], [0.6, 0.62], [0.4, 0.635]],
  [[0.2, 0.86], [0.42, 0.95], [0.56, 0.68], [0.375, 0.64]],
  [[0.62, 0.95], [0.93, 0.86], [0.63, 0.64], [0.47, 0.68]],
];
/** The floor from a height, looking straight ahead, at the distance d from the middle of the circle. */
const walk = (d) => {
  // Whoever stands nearer looks through a wider lens, so that one sees what the curve does.
  const [f, h] = [0.4 * mix(0.42, 1, clamp(d / 1.7)), 0.8];
  return [[f, 0.5, 0.5 * d], [0, 0.42, 0.42 * d + f * h], [0, 1, d]];
};
const degrees = (all) => all.map((a) => (a * Math.PI) / 180);
const SIX = degrees([165, 262, 25, 200, 95, 335]);
// Seen from inside the circle, these lie in the frame, and so do the three places where the sides meet.
const INSIDE = degrees([326, 295, 64, 23, 222, 152]);
const TENT = [[-1.15, 0.5], [0.95, 0.95], [0.35, -1.15]];
const PEAK = [0, 0, 2.5];

export default {
  setup() {
    const o = this;
    Object.assign(o, {
      four: VIEWS.street.map((q) => [...q]),
      goal: null,
      road: ROADS[0].map((q) => [...q]),
      roadGoal: 0,
      lamp: 4.6,
      angle: -0.62,
      tent: 0.5,
      knots: [0.62, 0.34, 0.5],
      only: 0,
      wish: 0,
      dGoal: 1.7,
      six: [...SIX],
      place: 1.7,
      placeGoal: 1.7,
      dual: [[0.62, 0.9], [-0.35, 0.72], [-1.15, 0.1]],
      held: null,
      spots: [],
    });
    const act = {
      ...Object.fromEntries(Object.keys(VIEWS).map((k) => [k, () => (o.goal = VIEWS[k])])),
      view: () => (o.roadGoal = (o.roadGoal + 1) % ROADS.length),
      third: () => (o.lampGoal = 3),
      away: () => (o.lampGoal = 400),
      lines: () => (o.wish = 1),
      space: () => (o.wish = 0),
      ellipse: () => (o.dGoal = 1.7),
      parabola: () => (o.dGoal = 1),
      hyperbola: () => (o.dGoal = 0.12),
      stand: () => {
        o.placeGoal = o.placeGoal > 1.5 ? 1 : o.placeGoal > 0.8 ? 0.15 : 1.7;
        if (o.placeGoal < 1) o.six = [...INSIDE];
        else if (o.placeGoal > 1) o.six = [...SIX];
      },
      mix: () => (o.six = o.six.map(() => Math.random() * TAU)),
      collinear: () => {
        const [p, q] = o.dual;
        const t = 1.55;
        o.dual = [p, q, [p[0] + (q[0] - p[0]) * t, p[1] + (q[1] - p[1]) * t]];
      },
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
        if (d < (s.r ?? 34) && (!best || d < best.d)) best = { d, s };
      }
      return best?.s;
    };
    const inside = ([x, y]) => x > o.r.x && x < o.r.x + o.r.w && y > o.r.y && y < o.r.y + o.r.h;
    o.cv.addEventListener("pointerdown", (e) => {
      const q = at(e);
      const s = near(q) ?? (inside(q) && o.sweep ? { move: o.sweep } : null);
      if (!s) return;
      o.held = { ...s, last: q };
      used[`horizon${o.k}`] = 1;
      o.cv.setPointerCapture(e.pointerId);
      e.preventDefault();
    });
    o.cv.addEventListener("pointermove", (e) => {
      const q = at(e);
      if (!o.held) {
        o.cv.style.cursor = near(q) ? "grab" : inside(q) && o.sweep ? "move" : "";
        return;
      }
      o.held.move(q, [q[0] - o.held.last[0], q[1] - o.held.last[1]]);
      o.held.last = q;
    });
    for (const n of ["pointerup", "pointercancel"]) o.cv.addEventListener(n, () => (o.held = null));
    // On a phone the page scrolls under a finger, unless it holds something.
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
    const near = (a, b) => (still ? b : Math.abs(a - b) < 1e-3 ? b : mix(a, b, 0.09));
    if (o.goal) {
      o.four = o.four.map((q, i) => q.map((v, k) => near(v, o.goal[i][k])));
      if (o.four.every((q, i) => q.every((v, k) => v === o.goal[i][k]))) o.goal = null;
    }
    o.road = o.road.map((q, i) => q.map((v, k) => near(v, ROADS[o.roadGoal][i][k])));
    if (o.lampGoal) {
      o.lamp = 1 / near(1 / o.lamp, 1 / o.lampGoal);
      if (Math.abs(1 / o.lamp - 1 / o.lampGoal) < 1e-3) Object.assign(o, { lamp: o.lampGoal, lampGoal: null });
    }
    o.only = near(o.only, o.wish);
    // The walk ends in good time, so that the name below is that of the curve.
    if (o.dGoal !== null) o.dist = Math.abs((o.dist ?? 1.7) - o.dGoal) < 0.02 ? o.dGoal : near(o.dist ?? 1.7, o.dGoal);
    o.place = near(o.place, o.placeGoal);
    o.k = clamp(Math.round(p), 0, 6);
    o.spots = [];
    o.sweep = null;
    const b = { ...o.r };
    const pen = { g, o, b, small: o.narrow, px: o.narrow ? 14 : 18, to: ([x, y]) => [b.x + b.w * x, b.y + b.h * y], from: ([x, y]) => [(x - b.x) / b.w, (y - b.y) / b.h] };
    g.save();
    g.globalAlpha = clamp(1.6 - 2.6 * Math.abs(p - o.k));
    g.beginPath();
    g.rect(b.x, b.y, b.w, b.h);
    g.clip();
    g.fillStyle = SKY;
    g.fillRect(b.x, b.y, b.w, b.h);
    [tile, rays, lamps, tent, curve, six, dual][o.k](pen);
    g.restore();
    g.save();
    g.globalAlpha = clamp(1.6 - 2.6 * Math.abs(p - o.k));
    g.strokeStyle = INK;
    g.lineWidth = o.narrow ? 3 : 5;
    g.strokeRect(b.x, b.y, b.w, b.h);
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
/** Words on a floor of tiles need a ground of their own. */
const label = (g, text, x, y, px, colour = INK, weight = 400) => {
  g.font = `${weight} ${px}px ${FACE}`;
  const w = g.measureText(text).width + px;
  g.fillStyle = "rgba(228,240,240,.93)";
  g.fillRect(x - w / 2, y - px * 1.12, w, px * 1.62);
  word(g, text, x, y, px, colour, "center", weight);
};
const path = (g, points, close = false) => {
  g.beginPath();
  points.forEach((q, i) => (i ? g.lineTo(...q) : g.moveTo(...q)));
  if (close) g.closePath();
};
const stroke = (g, points, colour, width, dash = []) => {
  path(g, points);
  g.strokeStyle = colour;
  g.lineWidth = width;
  g.setLineDash(dash);
  g.stroke();
  g.setLineDash([]);
};
const ball = (g, x, y, r, colour, rim = INK) => {
  g.beginPath();
  g.arc(x, y, r, 0, TAU);
  g.fillStyle = colour;
  g.fill();
  g.strokeStyle = rim;
  g.lineWidth = 2;
  g.stroke();
};
/** A whole line of the picture, given by its three numbers, as far as the frame needs it. */
const whole = (pen, l, colour, width, dash = []) => {
  const [a, b, c] = l;
  const n = Math.hypot(a, b);
  if (n < 1e-9 * Math.abs(c)) return;
  const m = [(-a * c) / n ** 2, (-b * c) / n ** 2];
  if (Math.hypot(...m) > 60) return;
  const middle = ((0.5 - m[0]) * -b + (0.5 - m[1]) * a) / n;
  const q = (t) => [m[0] - (b / n) * t, m[1] + (a / n) * t];
  stroke(pen.g, [pen.to(q(middle - 3)), pen.to(q(middle + 3))], colour, width, dash);
};

const floor = (pen, m, { reach = 13, unit = 1, colours = [CLAY, CREAM] } = {}) => {
  const { g, to } = pen;
  const image = (x, y, w = 1) => times(m, [x, y, w]);
  const eps = 0.03 * Math.abs(image(0.5 * unit, 0.5 * unit)[2]);
  const far = 4000;
  const all = front([image(-far, -far), image(far, -far), image(far, far), image(-far, far)], eps);
  path(g, all.map((v) => to(flat(v))), true);
  g.fillStyle = "#DE9F85";
  g.fill();
  for (const odd of [0, 1]) {
    g.beginPath();
    for (let i = -reach; i <= reach; i++)
      for (let j = -reach; j <= reach; j++) {
        if (((i + j) & 1) !== odd) continue;
        const q = front([[i, j], [i + 1, j], [i + 1, j + 1], [i, j + 1]].map(([x, y]) => image(x * unit, y * unit)), eps);
        q.forEach((v, k) => (k ? g.lineTo(...to(flat(v))) : g.moveTo(...to(flat(v)))));
        g.closePath();
      }
    g.fillStyle = colours[odd];
    g.fill();
  }
  // Far away the tiles melt into one another.
  const line = cross([m[0][0], m[1][0], m[2][0]], [m[0][1], m[1][1], m[2][1]]);
  return line;
};

const tile = (pen) => {
  const { g, o, b, to, from, small, px } = pen;
  const m = frame(o.four);
  const line = floor(pen, m);
  whole(pen, line, INK, 1.6);
  // The sides and one diagonal, up to the horizon.
  const corner = o.four.map((q) => [q[0], q[1], 1]);
  const runs = [[0, 1, BLUE], [3, 2, BLUE], [0, 3, GREEN], [1, 2, GREEN], [0, 2, INK]];
  for (const [i, j, colour] of runs) {
    const l = cross(corner[i], corner[j]);
    const end = cross(l, line);
    if (Math.abs(end[2]) < 1e-4 * Math.hypot(end[0], end[1])) {
      whole(pen, l, colour, 1.4, [6, 5]);
      continue;
    }
    const q = flat(end);
    stroke(g, [to(o.four[i]), to(q)], colour, 1.5, [6, 5]);
    stroke(g, [to(o.four[j]), to(q)], colour, 1.5, [6, 5]);
    ball(g, ...to(q), small ? 4 : 6, colour);
  }
  path(g, o.four.map(to), true);
  g.fillStyle = "rgba(245,184,28,.55)";
  g.fill();
  g.strokeStyle = INK;
  g.lineWidth = 2.5;
  g.stroke();
  o.four.forEach((q, i) => {
    const [x, y] = to(q);
    ball(g, x, y, small ? 9 : 12, GOLD);
    o.spots.push({ x, y, r: 40, move: (at) => {
      o.goal = null;
      const next = o.four.map((v, k) => (k === i ? from(at).map((c) => clamp(c, 0.02, 0.98)) : v));
      if (convex(next)) o.four = next;
    } });
  });
  if (!used.horizon0) {
    label(g, "Pull a corner", b.x + b.w / 2, b.y + b.h * 0.12, px * 1.1, INK, 600);
  }
};

// ── In space ─────────────────────────────────────────────────────────────────────────────────
/** A look at space from the side: turned by an angle, from a little above, with a mild perspective. */
const camera = (pen, angle, middle, zoom, tilt = 0.42) => {
  const { b } = pen;
  const [c, s, ct, st] = [Math.cos(angle), Math.sin(angle), Math.cos(tilt), Math.sin(tilt)];
  return ([x, y, z]) => {
    const [u, v, w] = [x - middle[0], y - middle[1], z - middle[2]];
    const [X, Y] = [u * c + v * s, -u * s + v * c];
    const depth = 1 / (1 + 0.055 * (Y * ct - w * st));
    return [b.x + b.w / 2 + X * zoom * depth, b.y + b.h / 2 - (w * ct + Y * st) * zoom * depth];
  };
};
const rays = (pen) => {
  const { g, o, b, small, px } = pen;
  const see = camera(pen, o.angle, [0, 2.6, 0.75], b.w / 5.4, 0.42);
  const eye = [0, 0, 1.25];
  const glass = 1.3;
  const pic = ([x, y]) => [(x * glass) / y, glass, eye[2] - (eye[2] * glass) / y];
  const fill = (q, colour, edge = null) => {
    path(g, q.map(see), true);
    g.fillStyle = colour;
    g.fill();
    if (edge) {
      g.strokeStyle = edge;
      g.lineWidth = 1.5;
      g.stroke();
    }
  };
  const quads = [];
  for (let i = -2; i < 2; i++) for (let j = 2; j < 7; j++) quads.push([[[i, j], [i + 1, j], [i + 1, j + 1], [i, j + 1]], (i + j) & 1, i === 0 && j === 3]);
  for (const [q, odd, own] of quads) fill(q.map(([x, y]) => [x, y, 0]), own ? GOLD : odd ? CREAM : CLAY, own ? INK : null);
  const mine = quads.find((q) => q[2])[0];
  mine.forEach((q) => stroke(g, [see([...q, 0]), see(eye)], INK, 1.3));
  // The glass, with the picture that is on it.
  const [W, top, low] = [1.35, 1.75, 0.18];
  fill([[-W, glass, low], [W, glass, low], [W, glass, top], [-W, glass, top]], "rgba(255,255,255,.5)", INK);
  for (const [q, odd, own] of quads) fill(q.map(pic), own ? GOLD : odd ? CREAM : CLAY, own ? INK : null);
  stroke(g, [see([-W, glass, eye[2]]), see([W, glass, eye[2]])], INK, 2);
  mine.forEach((q) => stroke(g, [see(pic(q)), see(eye)], INK, 1.3));
  // The ray that never comes to the floor.
  stroke(g, [see(eye), see([0, 7.4, eye[2]])], BLUE, 2.4, [8, 6]);
  for (const x of [0, 1]) stroke(g, [see([x, 2, 0]), see([x, 7, 0])], BLUE, 3);
  for (const x of [0, 1]) stroke(g, [see(pic([x, 2])), see([0, glass, eye[2]])], BLUE, 2);
  ball(g, ...see([0, glass, eye[2]]), small ? 4 : 6, BLUE);
  ball(g, ...see(eye), small ? 7 : 10, INK);
  const e = see(eye);
  word(g, "eye", e[0], e[1] - (small ? 13 : 18), px, INK);
  const h = see([W, glass, eye[2]]);
  word(g, "horizon", h[0] + 6, h[1] - 5, px * 0.9, INK, Math.sin(o.angle) < 0 ? "left" : "left");
  if (!used.horizon1) hint(g, "horizon1", "Drag to turn", b.x + b.w / 2, b.y + b.h * 0.94, 1, INK, `600 ${px}px ${FACE}`);
  o.sweep = (_, [dx]) => (o.angle = clamp(o.angle - dx * 0.007, -1.45, 1.45));
};

const lamps = (pen) => {
  const { g, o, b, to, from, small, px } = pen;
  const m = frame(o.road);
  whole(pen, floor(pen, m, { colours: ["#D9826A", CREAM] }), INK, 1.6);
  const X = 1;
  const at = (y) => times(m, [X, y, 1]);
  const end = times(m, [0, 1, 0]);
  stroke(g, [to(flat(at(-0.6))), to(flat(end))], INK, small ? 2.5 : 4);
  const unit = at(0)[2];
  const all = [0, 1, 2, o.lamp];
  const foot = all.map((y) => flat(at(y)));
  const order = [3, 2, 1, 0].sort((i, j) => all[j] - all[i]);
  for (const i of order) {
    const tall = (0.36 * b.h * unit) / at(all[i])[2];
    const [x, y] = to(foot[i]);
    stroke(g, [[x, y], [x, y - tall]], i === 3 ? CLAY : INK, Math.max(1.5, tall * 0.035));
    ball(g, x, y - tall, Math.max(2.5, tall * 0.07), GOLD);
    ball(g, x, y, small ? 4 : 6, i === 3 ? GOLD : "#fff");
    if (i < 3 || all[3] < 30) word(g, "ABCD"[i], x + (small ? 12 : 17), y + (small ? 12 : 15), px, INK, "center", 600);
    if (i === 3) o.spots.push(...[y, y - tall / 2, y - tall].map((v) => ({ x, y: v, r: 44, move: (q) => {
      // The place on the street whose picture is nearest to the finger.
      const [u, v2] = from(q);
      const [p0, p1] = [flat(end), flat(at(0))];
      const way = [p1[0] - p0[0], (p1[1] - p0[1]) * (b.h / b.w)];
      const s = clamp(((u - p0[0]) * way[0] + (v2 - p0[1]) * (b.h / b.w) * way[1]) / (way[0] ** 2 + way[1] ** 2), 0.004, 1);
      const w = times(inverse(m), [p0[0] + (p1[0] - p0[0]) * s, p0[1] + (p1[1] - p0[1]) * s, 1]);
      o.lampGoal = null;
      o.lamp = clamp(w[1] / w[2], 2.15, 400);
    } })));
  }
  const P = foot.map(to);
  const len = (i, j) => Math.hypot(P[i][0] - P[j][0], P[i][1] - P[j][1]) / (b.w / 100);
  const [AC, BD, BC, AD] = [len(0, 2), len(1, 3), len(1, 2), len(0, 3)];
  const y = b.y + (small ? 20 : 34);
  const x = b.x + b.w / 2;
  label(g, `in the picture: (${AC.toFixed(1)} · ${BD.toFixed(1)}) : (${BC.toFixed(1)} · ${AD.toFixed(1)}) ≈ ${((AC * BD) / (BC * AD)).toFixed(3)}`, x, y, px * 0.95);
  const L = o.lamp;
  const n = Math.abs(L - Math.round(L)) < 1e-9 ? String(L) : L.toFixed(2);
  label(g, `on the street, D at ${n}: ${((2 * (L - 1)) / L).toFixed(3)}${L > 100 ? ", in the limit 2" : ""}`, x, y + px * 1.75, px * 0.95, "#A33A22", 600);
  if (!used.horizon2) {
    hint(g, "horizon2", "Drag the lamp D", b.x + b.w * 0.5, b.y + b.h * 0.965, 1, INK, `600 ${px}px ${FACE}`);
  }
};

const tent = (pen) => {
  const { g, o, b, small, px } = pen;
  const see = camera(pen, o.tent, [0.15, 0.1, 0.72], b.w / 6.4, 0.5);
  const low = TENT.map(([x, y]) => [x, y, 0]);
  const high = low.map((q, i) => PEAK.map((v, k) => mix(q[k], v, o.knots[i])));
  const solid = 1 - o.only;
  const colours = [BLUE, GREEN, "#7A3E9D"];
  const pairs = [[0, 1], [1, 2], [2, 0]];
  const meet = pairs.map(([i, j]) => {
    const t = high[i][2] / (high[i][2] - high[j][2]);
    return high[i].map((v, k) => v + (high[j][k] - v) * t);
  });
  if (solid > 0.01) {
    g.save();
    g.globalAlpha *= solid;
    for (let i = -4; i < 4; i++)
      for (let j = -4; j < 4; j++) {
        path(g, [[i, j, 0], [i + 1, j, 0], [i + 1, j + 1, 0], [i, j + 1, 0]].map(see), true);
        g.fillStyle = (i + j) & 1 ? "#EFC9B4" : CREAM;
        g.fill();
      }
    g.restore();
  }
  const face = (q, colour) => {
    path(g, q.map(see), true);
    g.fillStyle = colour;
    g.globalAlpha *= mix(0.25, 0.8, solid);
    g.fill();
  };
  g.save();
  face(low, CLAY);
  g.restore();
  g.save();
  face(high, GOLD);
  g.restore();
  low.forEach((q) => stroke(g, [see(q), see(PEAK)], INK, 1.8));
  const S = meet.map(see);
  const long = [...S].sort((u, v) => u[0] - v[0] || u[1] - v[1]);
  const [u, v] = [long[0], long[2]];
  const l = Math.hypot(v[0] - u[0], v[1] - u[1]) || 1;
  const e = [((v[0] - u[0]) / l) * 900, ((v[1] - u[1]) / l) * 900];
  stroke(g, [[u[0] - e[0], u[1] - e[1]], [v[0] + e[0], v[1] + e[1]]], INK, small ? 2.5 : 3.5);
  pairs.forEach(([i, j], k) => {
    for (const t of [low, high]) {
      const [a, c, m] = [see(t[i]), see(t[j]), S[k]];
      const ends = [a, c, m].sort((p, q) => p[0] - q[0] || p[1] - q[1]);
      stroke(g, [ends[0], ends[2]], colours[k], small ? 2 : 2.6);
    }
  });
  S.forEach((q, k) => ball(g, ...q, small ? 5 : 7, colours[k]));
  ball(g, ...see(PEAK), small ? 4 : 6, INK);
  low.forEach((q, i) => {
    const [x, y] = see(q);
    ball(g, x, y, small ? 3 : 4.5, "#fff");
    word(g, `${"ABC"[i]}′`, x + (x < b.x + b.w / 2 ? -1 : 1) * px * 0.9, y + px * 0.9, px, INK, "center", 600);
  });
  high.forEach((q, i) => {
    const [x, y] = see(q);
    ball(g, x, y, small ? 7 : 9, GOLD);
    word(g, "ABC"[i], x + (x < b.x + b.w / 2 ? -1 : 1) * px * 1.1, y - px * 0.4, px, INK, "center", 600);
    o.spots.push({ x, y, r: 30, move: (p) => {
      const [f, t] = [see(low[i]), see(PEAK)];
      const s = ((p[0] - f[0]) * (t[0] - f[0]) + (p[1] - f[1]) * (t[1] - f[1])) / ((t[0] - f[0]) ** 2 + (t[1] - f[1]) ** 2);
      const next = o.knots.map((v, k) => (k === i ? clamp(s, 0.12, 0.88) : v));
      if (next.every((v, k) => Math.abs(v - next[(k + 1) % 3]) > 0.035)) o.knots = next;
    } });
  });
  if (!used.horizon3) hint(g, "horizon3", "Drag to turn, or slide a golden knot", b.x + b.w / 2, b.y + b.h * 0.96, 1, INK, `600 ${px}px ${FACE}`);
  o.sweep = (_, [dx]) => (o.tent -= dx * 0.008);
};

/** The picture of the unit circle: what lies in front of the eye, and what lies behind it. */
const circle = (pen, m, colour, width) => {
  const { g, to } = pen;
  let run = [];
  let side = 0;
  const flush = () => {
    if (run.length > 1) stroke(g, run, colour, width, side > 0 ? [] : [8, 7]);
    run = [];
  };
  const n = 1440;
  for (let i = 0; i <= n; i++) {
    const a = (TAU * (i + 0.37)) / n;
    const v = times(m, [Math.cos(a), Math.sin(a), 1]);
    const s = Math.sign(v[2]);
    const q = to(flat(v));
    if (s !== side || Math.abs(q[0]) > 9000 || Math.abs(q[1]) > 9000) flush();
    side = s;
    if (Math.abs(q[0]) <= 9000 && Math.abs(q[1]) <= 9000) run.push(q);
  }
  flush();
};
const name = (d) => (d > 1 ? "an ellipse" : d < 1 ? "a hyperbola" : "a parabola");
const curve = (pen) => {
  const { g, o, b, small, px } = pen;
  const m = walk(o.dist ?? 1.7);
  whole(pen, floor(pen, m, { unit: 0.5, reach: 20 }), INK, 1.6);
  circle(pen, m, BLUE, small ? 4 : 6);
  const d = o.dist ?? 1.7;
  label(g, name(d), b.x + b.w / 2, b.y + b.h - (small ? 12 : 20), px * 1.25, BLUE, 600);
  // Seen from above: the circle, the eye, and the line that has no picture.
  const r = small ? 17 : 28;
  const [x, y] = [b.x + b.w - r * 2.1, b.y + r * 1.9];
  g.fillStyle = "rgba(228,240,240,.95)";
  g.fillRect(x - r * 1.7, y - r * 1.5, r * 3.4, r * 5.3);
  g.strokeStyle = BLUE;
  g.lineWidth = 2.5;
  g.beginPath();
  g.arc(x, y, r, 0, TAU);
  g.stroke();
  stroke(g, [[x - r * 1.5, y + r * d], [x + r * 1.5, y + r * d]], CLAY, 2);
  ball(g, x, y + r * d, small ? 3 : 4.5, INK);
  if (!used.horizon4) hint(g, "horizon4", "Drag up and down to walk", b.x + b.w / 2, b.y + b.h * 0.35, 1, INK, `600 ${px}px ${FACE}`);
  o.sweep = (_, [, dy]) => {
    // The hand keeps its own count: the edge of the circle holds the walker a little, and the hand goes on.
    o.dGoal = null;
    o.held.walked = clamp((o.held.walked ?? o.dist) + (dy * 3) / b.h, 0, 3);
    o.dist = Math.abs(o.held.walked - 1) < 0.05 ? 1 : o.held.walked;
  };
};

const six = (pen) => {
  const { g, o, b, to, from, small, px } = pen;
  const m = walk(o.place);
  whole(pen, floor(pen, m, { unit: 0.5, reach: 20, colours: ["#E8B7A3", CREAM] }), "rgba(19,38,58,.5)", 1.2);
  circle(pen, m, BLUE, small ? 3 : 4);
  const P = o.six.map((a) => times(m, [Math.cos(a), Math.sin(a), 1]));
  const side = P.map((q, i) => cross(q, P[(i + 1) % 6]));
  const colours = [CLAY, GREEN, "#7A3E9D"];
  side.forEach((l, i) => whole(pen, l, colours[i % 3], small ? 1.6 : 2.2));
  const M = [0, 1, 2].map((i) => cross(side[i], side[i + 3]));
  const size = (v) => Math.hypot(...v);
  // The line through the two of the three points that are the least near to one another.
  const lines = [[0, 1], [1, 2], [2, 0]].map(([i, j]) => cross(M[i], M[j]).map((v) => v / (size(M[i]) * size(M[j]) || 1)));
  whole(pen, lines.sort((u, v) => size(v) - size(u))[0], INK, small ? 3 : 4.5);
  M.forEach((v, i) => {
    if (Math.abs(v[2]) > 1e-9 * size(v)) ball(g, ...to(flat(v)), small ? 6 : 8, colours[i]);
  });
  P.forEach((v, i) => {
    const [x, y] = to(flat(v));
    ball(g, x, y, small ? 9 : 12, "#fff");
    word(g, String(i + 1), x, y + (small ? 4.5 : 6), small ? 12 : 16, INK, "center", 600);
    o.spots.push({ x, y, r: 34, move: (q) => {
      const w = times(inverse(m), [...from(q), 1]);
      const a = Math.atan2(w[1] / w[2], w[0] / w[2]);
      if (o.six.every((c, k) => k === i || Math.abs(Math.sin((c - a) / 2)) > 0.02)) o.six[i] = a;
    } });
  });
  if (!used.horizon5) hint(g, "horizon5", "Drag the points", b.x + b.w / 2, b.y + b.h * 0.95, 1, INK, `600 ${px}px ${FACE}`);
};

const dual = (pen) => {
  const { g, o, b, to, small, px } = pen;
  const k = 0.2;
  const ratio = b.w / b.h;
  // The measure is the same in both directions, so that a circle is round.
  const place = ([x, y]) => [0.5 + k * x, 0.5 - k * y * ratio];
  const line = ([p, q, r]) => [p / k, -q / (k * ratio), r - (0.5 * p) / k + (0.5 * q) / (k * ratio)];
  g.fillStyle = CREAM;
  g.fillRect(b.x, b.y, b.w, b.h);
  g.strokeStyle = "rgba(19,38,58,.35)";
  g.lineWidth = 1.5;
  g.beginPath();
  g.arc(b.x + b.w / 2, b.y + b.h / 2, k * b.w, 0, TAU);
  g.stroke();
  const colours = [CLAY, GREEN, BLUE];
  o.dual.forEach((q, i) => whole(pen, line([q[0], q[1], -1]), colours[i], small ? 2.2 : 3.2));
  const [p, q, r] = o.dual.map((v) => [v[0], v[1], 1]);
  const l = cross(p, q);
  const off = Math.abs(dot(l, r)) / Math.hypot(l[0], l[1]);
  const one = off < 1e-6;
  if (one) {
    whole(pen, line(l), "rgba(19,38,58,.75)", 1.6, [7, 6]);
    // The line through the points is ax + by + c = 0, so the common point is (-a/c, -b/c).
    if (Math.abs(l[2]) > 1e-9) ball(g, ...to(place([-l[0] / l[2], -l[1] / l[2]])), small ? 6 : 8, INK);
  }
  o.dual.forEach((v, i) => {
    const [x, y] = to(place(v));
    ball(g, x, y, small ? 9 : 12, colours[i]);
    o.spots.push({ x, y, r: 36, move: (at) => {
      let w = [(at[0] - b.x - b.w / 2) / (k * b.w), -(at[1] - b.y - b.h / 2) / (k * b.w)];
      // Near the line through the other two, the point snaps onto it.
      const [s, t] = [0, 1, 2].filter((n) => n !== i).map((n) => o.dual[n]);
      const way = [t[0] - s[0], t[1] - s[1]];
      const n2 = way[0] ** 2 + way[1] ** 2;
      const u = ((w[0] - s[0]) * way[0] + (w[1] - s[1]) * way[1]) / n2;
      const foot = [s[0] + u * way[0], s[1] + u * way[1]];
      if (Math.hypot(foot[0] - w[0], foot[1] - w[1]) < 0.07) w = foot;
      if (Math.hypot(...w) > 0.08 && o.dual.every((c, n) => n === i || Math.hypot(c[0] - w[0], c[1] - w[1]) > 0.15)) o.dual = o.dual.map((c, n) => (n === i ? w : c));
    } });
  });
  label(g, one ? (small ? "On one line, through one point" : "Three points on one line, three lines through one point") : "Three points, three lines", b.x + b.w / 2, b.y + b.h - (small ? 12 : 22), px, INK, one ? 600 : 400);
  if (!used.horizon6) hint(g, "horizon6", "Drag the points", b.x + b.w / 2, b.y + (small ? 24 : 38), 1, INK, `600 ${px}px ${FACE}`);
};
