// The mathematics of the pieces, without a page. Points are pairs [x, y]; a coast is a list of points around the land.
export const TAU = 2 * Math.PI;
export const range = (n) => Array.from({ length: n }, (_, i) => i);
export const far = (a, b) => Math.hypot(a[0] - b[0], a[1] - b[1]);
export const say = (x, d = 2) => {
  const s = Math.abs(x) >= 1e6 ? x.toExponential(1) : x.toFixed(d);
  return (/^-0\.?0*$/.test(s) ? s.slice(1) : s).replace("-", "−");
};
export const area = (z) => z.reduce((s, p, i) => { const q = z[(i + 1) % z.length]; return s + (p[0] * q[1] - p[1] * q[0]) / 2; }, 0);
export const length = (z) => z.reduce((s, p, i) => s + far(p, z[(i + 1) % z.length]), 0);
export const polar = (r, n = 240) => range(n).map((k) => { const t = (TAU * k) / n, s = r(t); return [s * Math.cos(t), s * Math.sin(t)]; });
export const sized = (z, a) => { const k = Math.sqrt(a / area(z)); return z.map(([x, y]) => [k * x, k * y]); };

/** The solution of a[i] x[i-1] + b[i] x[i] + c[i] x[i+1] = d[i], read around a circle. */
function around(a, b, c, d) {
  const n = b.length, g = -b[0], line = (r) => {
    const u = [], x = [];
    let w = bb[0];
    x[0] = r[0] / w;
    for (let i = 1; i < n; i++) (u[i] = c[i - 1] / w), (w = bb[i] - a[i] * u[i]), (x[i] = (r[i] - a[i] * x[i - 1]) / w);
    for (let i = n - 2; i >= 0; i--) x[i] -= u[i + 1] * x[i + 1];
    return x;
  };
  const bb = [...b];
  bb[0] -= g;
  bb[n - 1] -= (a[0] * c[n - 1]) / g;
  const e = Array(n).fill(0);
  (e[0] = g), (e[n - 1] = c[n - 1]);
  const q = line(e);
  return d.map((r) => { const y = line(r), f = (y[0] + (a[0] * y[n - 1]) / g) / (1 + q[0] + (a[0] * q[n - 1]) / g); return y.map((v, i) => v - f * q[i]); });
}
/** One small step of the rule: each place moves by its curvature. */
export function step(z, h) {
  const n = z.length, l = z.map((p, i) => far(p, z[(i + 1) % n]));
  const a = [], b = [], c = [];
  for (let i = 0; i < n; i++) {
    const m = l[(i + n - 1) % n], k = (2 * h) / (m + l[i]);
    (a[i] = -k / m), (c[i] = -k / l[i]), (b[i] = 1 - a[i] - c[i]);
  }
  const [x, y] = around(a, b, c, [z.map((p) => p[0]), z.map((p) => p[1])]);
  return x.map((v, i) => [v, y[i]]);
}
/** The same line with places at equal distances. */
export function even(z, n = z.length) {
  const l = [0];
  z.forEach((p, i) => l.push(l[i] + far(p, z[(i + 1) % z.length])));
  const out = [], all = l[z.length];
  for (let k = 0, i = 0; k < n; k++) {
    const s = (all * k) / n;
    while (l[i + 1] < s) i++;
    const f = (s - l[i]) / (l[i + 1] - l[i]), p = z[i], q = z[(i + 1) % z.length];
    out.push([p[0] + f * (q[0] - p[0]), p[1] + f * (q[1] - p[1])]);
  }
  return out;
}
/** The life of a coast: `n` pictures at equal steps of the area, from the start to nearly the end. Every second element is one of time. */
export function life(z, n = 60, last = 0.985) {
  const A = area(z), out = [z];
  let now = even(z);
  for (let k = 1; k <= n; k++) {
    const goal = A * (1 - (last * k) / n);
    for (let j = 0; j < 400 && area(now) > goal; j++) {
      const left = (area(now) - goal) / TAU, h = Math.min(left, (0.004 * A) / TAU);
      now = step(now, Math.max(h, 1e-9 * A));
      const l = now.map((p, i) => far(p, now[(i + 1) % now.length]));
      if (Math.max(...l) > 1.7 * Math.min(...l)) now = even(now);
    }
    out.push(now);
  }
  return out;
}

export const star = (n) => sized(even(polar((t) => 1 + 0.65 * Math.cos(5 * t + Math.PI / 2) + 0.12 * Math.cos(10 * t + Math.PI), 4000), n), Math.PI);
export const STAR = star(300);
export const DISC = polar(() => 1);
export const sayIslands = (f, z) => (f === 0 ? `Both islands have the area 3.14. The coast of the round one is ${say(length(DISC))} long, that of the star ${say(length(STAR))}.` : `After the time ${say(f / 2, 3)} each island has the area ${say(Math.PI * (1 - f))}. The coasts are ${say(TAU * Math.sqrt(1 - f))} and ${say(length(z))} long.`);

/** An island with ten hands on fixed rays. Between two hands the radius goes from one value to the next, never beyond them, with two continuous derivatives. */
export function handed(r, n = 240) {
  const m = r.length;
  return polar((t) => { const u = (t / TAU) * m, i = Math.floor(u), f = u - i, a = r[i % m], b = r[(i + 1) % m]; return a + (b - a) * f * f * f * (10 - 15 * f + 6 * f * f); }, n);
}
/** `r`: the radius at the beginning, if the island is a disc. Then the numbers are those of the circle, and otherwise those of the polygon that is drawn. */
export const sayPull = (z, t, r = 0) => {
  const A = r ? Math.PI * (r * r - 2 * t) : area(z), L = r ? Math.sqrt(4 * Math.PI * A) : length(z), s = r ? 0 : L * L - 4 * Math.PI * A, about = r ? "" : "about ";
  return `${t ? `Time about ${say(t, 2)}. ` : ""}Area ${about}${say(A)}, coast ${about}${say(L)}. The surplus $L^2 - 4\\pi A$ is ${about}${say(s)}${t ? "" : `, and all is over at about the time ${say(A / TAU, 3)}`}.`;
};

/** The two nearest places of two closed polygons without a common point. Some nearest pair has a corner in it: along parallel sides one can shift a pair until it does. */
export const nearest = (y, z) => {
  let best = [Infinity];
  const look = (from, to, swap) => { for (const p of from) for (let j = 0; j < to.length; j++) { const a = to[j], b = to[(j + 1) % to.length], u = [b[0] - a[0], b[1] - a[1]], t = Math.min(1, Math.max(0, ((p[0] - a[0]) * u[0] + (p[1] - a[1]) * u[1]) / (u[0] ** 2 + u[1] ** 2 || 1))), q = [a[0] + t * u[0], a[1] + t * u[1]], d = far(p, q); if (d < best[0]) best = swap ? [d, q, p] : [d, p, q]; } };
  look(y, z, false), look(z, y, true);
  return best;
};
export const crossing = (y, z) => { const side = (a, b, c) => (b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0]); return y.some((p, i) => { const q = y[(i + 1) % y.length]; return z.some((r, j) => { const s = z[(j + 1) % z.length]; return side(p, q, r) * side(p, q, s) < 0 && side(r, s, p) * side(r, s, q) < 0; }); }); };
export const lake = (n) => polar((t) => 2.1 + 0.3 * Math.cos(3 * t) + 0.12 * Math.sin(7 * t), n);
export const LAKE = lake(200);
export const SMALL = sized(polar((t) => 1 + 0.45 * Math.cos(4 * t), 200), 1.5);

// The reaper: a cape of the width w whose tip is at the height h, land above.
export const reaper = (w, h = 0, top = 6, n = 80) => { const a = Math.acosh(Math.exp((Math.PI * (top - h)) / w)); return range(n + 1).map((k) => { const s = a * (-1 + (2 * k) / n); return [(w / Math.PI) * Math.atan(Math.sinh(s)), h + (w / Math.PI) * Math.log(Math.cosh(s))]; }); };
export const paperclip = (T, n = 120) => { const a = Math.acos(Math.exp(-T)), up = range(n + 1).map((k) => { const x = a * Math.cos((Math.PI * k) / n); return [x, Math.acosh(Math.max(1, Math.exp(T) * Math.cos(x)))]; }); return [...up, ...up.slice(1, -1).reverse().map(([x, y]) => [x, -y])]; };
export const sayCape = (w, t) => `Time ${say(t)}. The tip of your cape has the speed ${say(Math.PI / w)}. It has gone back by ${say((Math.PI / w) * t)}, and your cape has lost the area ${say(Math.PI * t)}. So have the two others.`;

// Small waves.
export const wave = (n, R, e = 0.1) => e * R ** (n * n - 2);
export const percent = (x) => (x >= 0.001 ? say(100 * x, x < 0.01 ? 2 : 1) : x.toExponential(1).replace(/(.*)e-(\d+)/, (_, a, b) => `$${a} \\cdot 10^{-${b - 2}}$`));
export const sayRipples = (n, R) => `The radius is ${say(R)}, and the picture is enlarged so that one sees the shape. To first order the waves are ${percent(wave(n, R))} percent of the radius high. At the beginning it was 10 percent.`;

// Rings.
export const SHAPES = [["disc", polar(() => 1, 200)], ["oval", range(200).map((k) => [1.7 * Math.cos((TAU * k) / 200), 0.8 * Math.sin((TAU * k) / 200)])], ["track", (() => { const o = []; for (let k = 0; k <= 60; k++) { const t = -Math.PI / 2 + (Math.PI * k) / 60; o.push([1 + 0.7 * Math.cos(t), 0.7 * Math.sin(t)]); } for (let k = 0; k <= 60; k++) { const t = Math.PI / 2 + (Math.PI * k) / 60; o.push([-1 + 0.7 * Math.cos(t), 0.7 * Math.sin(t)]); } return o; })()]];
/** The largest disc inside and the smallest one around, for the three shapes. */
export const DISCS = { disc: [1, 1], oval: [0.8, 1.7], track: [0.7, 1.7] };
const corner = (t) => (Math.abs(t) < 1e-9 ? 0 : Math.abs(t - 1) < 1e-9 ? 1 : t);
/** In how many points the circle meets the coast. A place where it only touches counts once, and a corner belongs only to the side that begins there. */
export const hits = (z, c, r) => z.reduce((n, p, i) => {
  const q = z[(i + 1) % z.length], [ux, uy] = [q[0] - p[0], q[1] - p[1]], [vx, vy] = [p[0] - c[0], p[1] - c[1]];
  const a = ux * ux + uy * uy, b = ux * vx + uy * vy, d = b * b - a * (vx * vx + vy * vy - r * r);
  if (a === 0 || d < -1e-12 * a) return n;
  if (d <= 1e-12 * a) { const t = corner(-b / a); return n + (t >= 0 && t < 1 ? 1 : 0); }
  return n + [(-b - Math.sqrt(d)) / a, (-b + Math.sqrt(d)) / a].map(corner).filter((t) => t >= 0 && t < 1).length;
}, 0);
export const inside = (z, [x, y]) => z.reduce((o, p, i) => { const q = z[(i + 1) % z.length]; return p[1] > y !== q[1] > y && x < p[0] + ((y - p[1]) * (q[0] - p[0])) / (q[1] - p[1]) ? !o : o; }, false);
const near = (z, c) => Math.min(...z.map((p, i) => { const q = z[(i + 1) % z.length], u = [q[0] - p[0], q[1] - p[1]], a = u[0] ** 2 + u[1] ** 2 || 1, t = Math.min(1, Math.max(0, ((c[0] - p[0]) * u[0] + (c[1] - p[1]) * u[1]) / a)); return far(c, [p[0] + t * u[0], p[1] + t * u[1]]); }));
/** A ring whose disc meets the island, thrown by chance. */
export function thrown(z, r, random = Math.random) {
  const [w, h] = [1.8 + r, 1.1 + r];
  for (;;) { const c = [w * (2 * random() - 1), h * (2 * random() - 1)]; if (inside(z, c) || near(z, c) <= r) return c; }
}
export const meanHits = (z, r) => { const L = length(z); return (4 * r * L) / (area(z) + r * L + Math.PI * r * r); };
/** How large the picture of the island may be, so that all rings fit into it. */
export const ringScale = (r) => Math.min(68, 214 / (1.05 + 2 * r), 324 / (1.75 + 2 * r));
export const sayThrows = (l) => (l.length ? `Rings: ${l.length}. The last one met the coast in ${l.at(-1)} ${l.at(-1) === 1 ? "point" : "points"}. In the mean of all rings: ${say(l.reduce((x, y) => x + y, 0) / l.length)}.` : "Throw a ring. Only throws count for which the ring or its inside meets the island.");
export const sayRings = (name, r, l) => {
  const z = SHAPES.find((s) => s[0] === name)[1], [a, b] = DISCS[name], zero = l.filter((n) => n === 0).length, fits = r < a ? "The ring is so small that its disc fits into the island." : r > b ? "The ring is so large that the island fits into it." : "Neither does the disc of the ring fit into the inside of the island, nor the island into the inside of the ring.";
  return `${fits} ${l.length ? `Rings: ${l.length}. Meetings in the mean: ${say(l.reduce((x, y) => x + y, 0) / l.length)}, by the theorem ${say(meanHits(z, r))}. Without any meeting: ${zero}.` : "Throw it. Only throws count for which the disc of the ring meets the island."}`;
};

// A cell with n walls that are arcs, and with walls that go away from its corners along rays.
export function cellPath(n, R = 1, m = 24) {
  const turn = TAU / n - Math.PI / 3, out = [];
  for (let k = 0; k < n; k++) {
    const a = [R * Math.cos((TAU * k) / n), R * Math.sin((TAU * k) / n)], b = [R * Math.cos((TAU * (k + 1)) / n), R * Math.sin((TAU * (k + 1)) / n)], dir = Math.atan2(b[1] - a[1], b[0] - a[0]), c = far(a, b);
    for (let j = 0; j < m; j++) {
      if (Math.abs(turn) < 1e-9) { out.push([a[0] + ((b[0] - a[0]) * j) / m, a[1] + ((b[1] - a[1]) * j) / m]); continue; }
      const rad = c / (2 * Math.sin(turn / 2)), s = dir - turn / 2, t = (turn * j) / m;
      out.push([a[0] + rad * (Math.sin(s + t) - Math.sin(s)), a[1] - rad * (Math.cos(s + t) - Math.cos(s))]);
    }
  }
  return out;
}
export const cellArea = (n, t) => 1 + (Math.PI / 3) * (n - 6) * t;
export const cellEnd = (n) => (n < 6 ? 3 / (Math.PI * (6 - n)) : Infinity);
export const sayCell = (n, t) => {
  const A = cellArea(n, t), bend = n < 6 ? "bulge outwards" : n > 6 ? "bend inwards" : "are straight";
  return A <= 1e-9 ? `The cell with ${n} walls is gone, at the time ${say(cellEnd(n), 3)}.` : `${n} walls that ${bend}, with 120 degrees at each corner, drawn with arcs of circles as in foam. Time ${say(t)}, area ${say(A)}. The picture shows the law for the area, and not how each single wall moves.`;
};

// Lines that cross themselves: a figure eight with unequal loops, and a line with a small loop inside.
export const EIGHT = range(600).map((k) => { const t = (TAU * k) / 600; return [1.5 * Math.cos(t) - 0.3, 1.2435 * Math.sin(t) * (Math.cos(t) + 0.32)]; });
export const INNER = polar((t) => 0.62 + 1.25 * Math.cos(t), 300);
/** The two loops at the crossing on the x-axis, as lists of points. The line is symmetric to this axis. */
export function loops(z) {
  const n = z.length, h = n / 2;
  let i = 1;
  while (i < h && z[i][1] * z[i + 1][1] > 0) i++;
  if (i >= h - 1) return null;
  const j = n - i, [p, q] = [z[i], z[i + 1]], x = [p[0] - (p[1] * (q[0] - p[0])) / (q[1] - p[1] || 1), 0];
  return [[x, ...z.slice(j), ...z.slice(0, i + 1)], [x, ...z.slice(i + 1, j)]];
}
/** The life of such a line up to the moment at which its small loop is nearly gone. */
export function crossedLife(z, n = 50) {
  const small = (w) => { const l = loops(w); return l ? Math.min(...l.map((p) => Math.abs(area(p)))) : 0; }, A = small(z), all = [[0, z]];
  let now = z, t = 0;
  while (small(now) > 0.08 * A && t < 3) {
    const h = 0.0008;
    now = step(now, h).map(([x, y], i, l) => { const q = l[(l.length - i) % l.length]; return [(x + q[0]) / 2, (y - q[1]) / 2]; });
    t += h;
    all.push([t, now]);
  }
  return range(n + 1).map((k) => all[Math.round((k * (all.length - 1)) / n)]);
}
export const sayLoop = (name, [t, z]) => { const l = loops(z), [a, b] = l.map((p) => Math.abs(area(p))).sort((x, y) => y - x); return name === "eight" ? `Time ${say(t)}. The loops have the areas ${say(a)} and ${say(b)}, up to small errors of the calculation. By the rule their difference does not change. It is about ${say(a - b, 1)}.` : `Time ${say(t)}. The small loop has the area ${say(b)}. The piece between it and the outer line has the area ${say(a - b)}.`; };

/** At `n` places of the coast, the first of them at a tip: the place, and where its speed would bring it in a short time. */
export function speeds(z, n) {
  const w = even(z, z.length), m = w.length, l = length(w) / m, h = 0.09 / (4 * l * l), r = w.map((p) => far(p, [0, 0])), tip = r.indexOf(Math.max(...r));
  return range(n).map((k) => { const i = (tip + Math.round((k * m) / n)) % m, [a, b, c] = [w[(i + m - 2) % m], w[i], w[(i + 2) % m]]; return [b, [b[0] + h * (a[0] - 2 * b[0] + c[0]), b[1] + h * (a[1] - 2 * b[1] + c[1])]]; });
}

export const sayClip = (T) => { const a = Math.acos(Math.exp(-T)); return `Time ${say(-T, 2)}. The island is ${say(2 * a)} wide and ${say(2 * Math.acosh(Math.exp(T)))} long. The dashed lines are two reapers of the width ${say(Math.PI)} with the same tips.`; };

/** Two discs of radius 1 with a tongue of the length l and the width 1/l between them: its coast, and its length, area and the integral of the squared bend. */
export function tongue(l) {
  const e = 1 / l, q = 0.25, u = Math.asin((q + e / 2) / (1 + q)), c = (1 + q) * Math.cos(u), edge = Math.sqrt(1 - (e * e) / 4), M = l / 2 + edge, turn = Math.PI / 2 - u, arc = (x, y, r, a, b, n) => range(n + 1).map((k) => { const t = a + ((b - a) * k) / n; return [x + r * Math.cos(t), y + r * Math.sin(t)]; });
  const right = [...arc(M - c, -q - e / 2, q, Math.PI / 2, u, 8), ...arc(M, 0, 1, u - Math.PI, Math.PI - u, 80), ...arc(M - c, q + e / 2, q, -u, -Math.PI / 2, 8)], L = 2 * (l - 2 * (c - edge)) + 2 * (TAU - 2 * u) + 4 * q * turn;
  const z = [...right, ...right.map(([x, y]) => [-x, -y])];
  // the polygon and, for each step of an arc, the piece between chord and arc: less land where the coast turns to the right
  const cap = (r, a, b, n) => { const d = (b - a) / n; return (n * r * r * (d - Math.sin(d))) / 2; };
  return { z, L, A: area(z) + 2 * (2 * cap(q, Math.PI / 2, u, 8) + cap(1, u - Math.PI, Math.PI - u, 80)), K: 2 * (TAU - 2 * u) + (4 * turn) / q };
}
export const sayTongue = (l) => { const { L, A, K } = tongue(l), low = K > (Math.PI * L) / A; return `Length of the tongue ${l}, width ${say(1 / l, 3)}. Here $\\int\\kappa^2\\,ds$ is ${say(K, 1)}, and $\\frac{\\pi L}A$ is ${say((Math.PI * L) / A, 1)}. The ${low ? "first" : "second"} number is larger, so the island becomes ${low ? "rounder" : "less round"} at first.`; };
export const sayHoney = (e) => `All walls are straight, and all angles are 120 degrees. The cells of the middle row have ${e === 0 ? "the same area as all others" : `${say(1 + (2 * e) / 3)} times the area of the others`}.`;
