// What the pieces calculate and say. Plain functions, so that check.mjs can test them.

/** Twice the signed area: positive if c lies on the left of the way from a to b (y upwards). */
export const area = (a, b, c) => (b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0]);
const far = (p, q) => Math.hypot(p[0] - q[0], p[1] - q[1]);
const between = (p, q, f) => p.map((x, i) => x + f * (q[i] - x));

// ---- three points
export const three = { start: [[-120, 70], [110, 95], [20, -85]], goal: [[-120, -70], [110, -95], [20, 85]] };
/** The place of point i after a pull to `to`: as far on the straight way there as the rule allows. */
export function pull(points, i, to, least = 900) {
  const at = (f) => area(...points.map((p, j) => (j === i ? between(p, to, f) : p))), now = Math.sign(at(0));
  if (at(1) * now >= least) return { to, free: true };
  // the area changes evenly along the straight way
  const f = Math.max(0, (Math.abs(at(0)) - least) / (Math.abs(at(0)) - at(1) * now));
  return { to: between(points[i], to, Math.min(1, f)), free: false };
}
export const home = (points, goal, near = 14) => points.map((p, i) => far(p, goal[i]) < near);
export function threeWords(points, goal, free) {
  const n = home(points, goal).filter(Boolean).length;
  const there = n === 3 ? "All three points are in their places." : n === 2 ? "Two points are in their places. The third is not." : n === 1 ? "One point is in its place." : "No point is in its place yet.";
  return free ? there : `${there} The drawing stops here, a little before the three would be on one line.`;
}

// ---- four points and their sixteen rows
export const triples = [[0, 1, 2], [0, 1, 3], [0, 2, 3], [1, 2, 3]];
export const row = (p, least = 0) => triples.map((t) => {
  const a = area(...t.map((i) => p[i]));
  return Math.abs(a) <= least ? "0" : a > 0 ? "+" : "−";
}).join("");
export const rows = Array.from({ length: 16 }, (_, k) => [8, 4, 2, 1].map((b) => (k & b ? "−" : "+")).join(""));
export const rowWords = (now, lit) => {
  const count = lit === 1 ? "1 of the 16 rows is lit." : `${lit} of the 16 rows are lit.`;
  return now.includes("0") ? `Three of the points are on one line, or nearly. ${count}` : count;
};

// ---- four sticks. A is at (0, 0) and B at (a, 0).
export const frames = [[5, 2, 4, 6], [4, 3, 5, 7], [6, 5, 2, 4], [6, 4, 3, 4]];
const cosine = (x) => Math.acos(Math.max(-1, Math.min(1, x)));
export const reach = ([a, b, c, d]) => [Math.max(Math.abs(a - b), Math.abs(c - d)), Math.min(a + b, c + d)];
/** The shape with the diagonal x; `up` says on which side of the diagonal B and D lie. */
export function shape([a, b, c, d], x, [sb, sd]) {
  const g = -sb * cosine((a * a + x * x - b * b) / (2 * a * x)), h = g + sd * cosine((d * d + x * x - c * c) / (2 * d * x));
  return { C: [x * Math.cos(g), x * Math.sin(g)], D: [d * Math.cos(h), d * Math.sin(h)] };
}
/** Which triangle is flat at the lower and at the upper end: 0 for B, 1 for D. */
export const doors = ([a, b, c, d]) => [Math.abs(a - b) > Math.abs(c - d) ? 0 : 1, a + b < c + d ? 0 : 1];
/** The closed circuit of shapes that begins with these sides, as a list. */
export function circuit(f, sides, n = 240) {
  const [lo, hi] = reach(f), [low, high] = doors(f), list = [], start = String(sides);
  let s = [...sides];
  do {
    for (const [dir, door] of [[1, high], [-1, low]]) {
      for (let k = 0; k < n; k++) {
        const w = (Math.PI * k) / n, y = (1 - dir * Math.cos(w)) / 2;
        list.push(shape(f, lo + (hi - lo) * y, s));
      }
      s = s.map((x, i) => (i === door ? -x : x));
    }
  } while (String(s) !== start);
  return list;
}
/** The most open shape in the first quarter of the circuit: there both triangles are large. */
export const open = (ring, a) => {
  const size = ({ C, D }) => Math.min(Math.abs(area([0, 0], [a, 0], C)), Math.abs(area([0, 0], C, D)));
  let best = 1;
  for (let i = 1; i < ring.length / 4; i++) if (size(ring[i]) > size(ring[best])) best = i;
  return best;
};
/** Where a shape of the circuit stands among the four copies: [diagonal, side of B, side of D]. */
export const standing = (s, a) => [Math.hypot(...s.C), area([0, 0], s.C, [a, 0]) > 0 ? 1 : -1, area([0, 0], s.C, s.D) > 0 ? 1 : -1];
/** `name` is the corner whose door is near, and `flat` says that its triangle is flat. */
export const doorWords = ([, b, d], name, flat = false) => {
  const side = (s) => (s > 0 ? "on the left" : "on the right");
  if (flat) return `${name} lies on the line through A and C: here is its door. ${name === "B" ? "D" : "B"} is ${side(name === "B" ? d : b)} of the way from A to C.`;
  return `B is ${side(b)} and D ${side(d)} of the way from A to C.${name ? ` The triangle with ${name} is nearly flat. Its door is nearby.` : ""}`;
};
export const mirror = ({ C, D }) => ({ C: [C[0], -C[1]], D: [D[0], -D[1]] });
export const apart = (s, t) => Math.max(far(s.C, t.C), far(s.D, t.D));
/** From place i of a closed list on, as long as `cost` becomes smaller. */
export function descend(list, i, cost) {
  const n = list.length;
  for (const step of [1, -1]) {
    let j = i;
    while (cost(list[(j + step + n) % n]) < cost(list[j])) j = (j + step + n) % n;
    if (j !== i) return j;
  }
  return i;
}
export const pieces = (f) => {
  const s = [...f].sort((x, y) => x - y);
  return s[0] + s[3] < s[1] + s[2] ? 2 : 1;
};

// ---- the roots of a real polynomial of degree four. `with` is the partner of a root, or -1.
export const rootsStart = () => ({ z: [[-1.7, 0], [-0.6, 0], [0.5, 0], [1.6, 0]], mate: [-1, -1, -1, -1] });
export const equal = ({ z }) => z.some((p, i) => z.some((q, j) => j > i && far(p, q) < 1e-9));
export const real = ({ z }) => z.filter((p) => p[1] === 0).length;
export function pullRoot({ z, mate }, i, [x, y], snap = 0.09) {
  z = z.map((p) => [...p]);
  mate = [...mate];
  x = Math.max(-2.2, Math.min(2.2, x));
  y = Math.max(-1.1, Math.min(1.1, y));
  const m = mate[i];
  const alone = () => {
    // along the line, but not past another real root
    const from = z[i][0], others = z.map((p, j) => [p, j]).filter(([p, j]) => j !== i && p[1] === 0);
    let hit = others.filter(([p]) => (x > from ? p[0] > from && p[0] <= x + snap : p[0] < from && p[0] >= x - snap)).sort((p, q) => Math.abs(p[0][0] - from) - Math.abs(q[0][0] - from))[0];
    if (!hit) return void (z[i] = [x, 0]);
    const j = hit[1];
    z[i] = [z[j][0], 0];
    if (mate[j] < 0) (mate[i] = j), (mate[j] = i);
    else z[i] = [z[j][0] + (from < z[j][0] ? -snap : snap), 0];
  };
  if (m < 0) alone();
  else if (Math.abs(y) > snap) {
    if (z.every((p, j) => j === i || j === m || (far(p, [x, y]) > snap && far(p, [x, -y]) > snap))) (z[i] = [x, y]), (z[m] = [x, -y]);
  } else if (z[i][1] !== 0) {
    const free = z.every((p, j) => j === i || j === m || p[1] !== 0 || Math.abs(p[0] - x) > snap);
    if (free) (z[i] = [x, 0]), (z[m] = [x, 0]);
  } else if (Math.abs(x - z[i][0]) > snap) {
    mate[i] = mate[m] = -1;
    alone();
  }
  return { z, mate };
}
/** The value of the polynomial at a real x. */
export const value = ({ z, mate }, x) => z.reduce((v, [a, b], i) => (b === 0 ? v * (x - a) : i < mate[i] ? v * ((x - a) ** 2 + b * b) : v), 1);
export const rootWords = (s) => {
  const n = real(s);
  if (equal(s)) return "Two roots are equal. The graph touches the line there. Now you can pull them off the line, or apart.";
  return n === 4 ? "Four real roots. The graph crosses the line four times." : n === 2 ? "Two real roots, and two that are mirror images of each other." : "No real root. The graph does not meet the line.";
};

// ---- two roads; lengths in metres
const smooth = (p, n) => {
  // a curve through the points p
  const out = [];
  for (let i = 0; i < p.length - 1; i++) for (let k = 0; k < n; k++) {
    const [a, b, c, d] = [p[i - 1] ?? p[i], p[i], p[i + 1], p[i + 2] ?? p[i + 1]], t = k / n;
    out.push([0, 1].map((j) => 0.5 * (2 * b[j] + (c[j] - a[j]) * t + (2 * a[j] - 5 * b[j] + 4 * c[j] - d[j]) * t * t + (3 * b[j] - a[j] - 3 * c[j] + d[j]) * t ** 3)));
  }
  return [...out, p.at(-1)];
};
const first = [[10, 60], [40, 28], [78, 20], [96, 44], [72, 70], [84, 98], [122, 100], [142, 74], [128, 42], [150, 18], [186, 26], [196, 58], [222, 66]];
const shift = [[0, 0], [2, 13], [6, 14], [-14, 4], [-13, -5], [-9, 11], [6, 14], [15, 3], [14, 5], [5, 15], [-6, 15], [-14, 6], [0, 0]];
export const roads = [smooth(first, 40), smooth(first.map((p, i) => [p[0] + shift[i][0], p[1] + shift[i][1]]), 40)];
export const rope = 20, load = 11;
export const last = roads[0].length - 1;
export const gap = (i, j) => far(roads[0][i], roads[1][j]);
/** Bring one wagon towards the place `to`, step by step, as long as the loads do not overlap. */
export function drive(place, who, to) {
  const p = [...place], step = Math.sign(to - p[who]);
  while (p[who] !== to) {
    p[who] += step;
    if (gap(...p) < 2 * load) return (p[who] -= step), { place: p, free: false };
  }
  return { place: p, free: true };
}
/** How much of each road is behind one, from 0 to 1. */
export const behind = roads.map((road) => {
  const sum = [0];
  for (let i = 1; i < road.length; i++) sum.push(sum[i - 1] + far(road[i - 1], road[i]));
  return sum.map((x) => x / sum.at(-1));
});
export const at = (who, share) => behind[who].findIndex((x) => x >= share - 1e-12);
/** The way of the friends: side by side, never more than the rope apart. */
export const friends = Array.from({ length: last + 1 }, (_, i) => [i, i]);
export const wagonWords = ([i, j], free) => (i === last && j === 0 ? "Both wagons have arrived." : `The middles are ${Math.round(gap(i, j))} metres apart.${free ? "" : " One step more, and the loads would overlap. So this wagon must stop."}`);

// ---- the moth
export const moth = (turns) => {
  const r = 1 + 1 / turns, w = 2 * Math.PI * turns;
  return [r * Math.cos(w), r * Math.sin(w)];
};
export const mothWords = (turns) => {
  // The slider moves in hundredths of a round. What is rounded is called so.
  const n = Number((turns - 1).toFixed(2)), left = 2 ** -n, cm = 100 / (1 + n);
  const about = (x, shown) => (Math.abs(x - shown) < 1e-9 ? "" : "about ");
  const parts = Math.round(1 / left), time = left > 0.01 ? about(left, +left.toFixed(2)) + left.toFixed(2) : `${about(1 / left, parts)}1/${parts.toLocaleString("en-GB").replace(/,/g, " ")}`;
  const far = cm >= 10 ? String(Math.round(cm)) : cm.toFixed(1);
  return `${n === 1 ? "1 round" : `${Number.isInteger(n) ? n : n.toFixed(2)} rounds`} flown. Time left: ${time}. The moth is ${about(cm, +far)}${far} cm outside the circle.`;
};

// ---- thirteen points, by their weights on the corners 1, 2, 3
export const thirteen = (s, t, u) => [
  [1, 0, 0], [0, 1, 0], [0, 0, 1], [1, 1, 1], [s, 0, 1], [s, 1, 1], [0, t, 1], [1, t, 1], [1, u, 0],
  [s * t, t, 1 - s * u], [s + t - u - s * t + s * u, t - u + s * u, 1 - u + s * u], [s + t - s * t - s * s * u, t, 1 - s * u], [s * (t - u + s * u), t - u + s * u, 1 - u + s * u],
];
export const det = (a, b, c) => a[0] * (b[1] * c[2] - b[2] * c[1]) - a[1] * (b[0] * c[2] - b[2] * c[0]) + a[2] * (b[0] * c[1] - b[1] * c[0]);
/** The units of the weights at the three corners in the drawing, and the total weight of a point. */
export const unit = [0.96, 1.27, 1];
export const total = (w) => w[0] * unit[0] + w[1] * unit[1] + w[2] * unit[2];
/** The points that are not in the plane, since their total is 0. */
export const lost = (p) => p.flatMap((w, i) => (Math.abs(total(w)) < 1e-9 ? [i] : []));
export const all = [];
for (let i = 0; i < 13; i++) for (let j = i + 1; j < 13; j++) for (let k = j + 1; k < 13; k++) all.push([i, j, k]);
const sign = (x) => (Math.abs(x) < 1e-12 ? 0 : Math.sign(x));
/** The table of the drawing: a point with a negative total has its three weights with the wrong signs. */
export const table = (p) => {
  const turn = p.map((w) => Math.sign(total(w)));
  return all.map(([i, j, k]) => sign(det(p[i], p[j], p[k])) * turn[i] * turn[j] * turn[k]);
};
export const one = [1 / 4, 7 / 12, 1 / 3], two = [7 / 12, 5 / 12, 1 / 3];
const first13 = table(thirteen(...one));
export const changed = (p) => table(p).flatMap((x, i) => (x === first13[i] ? [] : [all[i]]));
/** A number of a slider in words: the shares of the two given pictures are exact, all others have three decimals. */
export const share = (x) => {
  const name = [["1/3", 1 / 3], ["5/12", 5 / 12], ["7/12", 7 / 12]].find(([, y]) => x === y)?.[0];
  return (name ? `${name} ≈ ` : "") + x.toFixed(3);
};
const listed = (a) => (a.length < 2 ? a.join("") : `${a.slice(0, -1).join(", ")} and ${a.at(-1)}`);
/** Which points one cannot see in the drawing, because they lie outside the view [x, y, width, height] or on another point. `gone` are those without a place. */
export const unseen = (q, gone, [x, y, w, h]) => {
  const there = q.map((p, i) => [p, i]).filter(([, i]) => !gone.includes(i));
  const out = there.filter(([p]) => p[0] < x || p[0] > x + w || p[1] < y || p[1] > y + h).map(([, i]) => i + 1);
  const pairs = there.flatMap(([p, i]) => there.filter(([r, j]) => j > i && far(p, r) < 14).map(([, j]) => `${i + 1} with ${j + 1}`));
  return (out.length ? ` ${out.length === 1 ? "The point" : "The points"} ${listed(out)} ${out.length === 1 ? "lies" : "lie"} outside this drawing.` : "") + (pairs.length ? ` Some points coincide, or nearly: ${listed(pairs)}.` : "");
};
/** The triples that lie on one line now. */
export const inLine = (p) => table(p).flatMap((x, i) => (x === 0 ? [all[i]] : []));
export const onLine = all.filter((_, i) => first13[i] === 0);
export const tableWords = (list) => {
  if (!list.length) return "None of the 286 entries has changed.";
  return `${list.length} of the 286 entries ${list.length === 1 ? "has" : "have"} changed.`;
};

// ---- painting: sets made of little squares. A square of the set is a letter of a row.
const field = (w, h, inside) => Array.from({ length: h }, (_, y) => Array.from({ length: w }, (_, x) => (inside(x + 0.5, y + 0.5) ? 1 : 0)));
export const sets = {
  ring: { name: "A ring", cells: field(36, 24, (x, y) => ((r) => r < 11.4 && r > 5.5)(Math.hypot(x - 18, y - 12))), cut: [] },
  split: { name: "A square without one line", cells: field(36, 24, (x, y) => x > 7 && x < 29 && y > 1 && y < 23), cut: [18] },
  tail: { name: "Two discs and a thin bridge", cells: field(36, 24, (x, y) => Math.hypot(x - 9, y - 12) < 7.5 || Math.hypot(x - 28, y - 12) < 6.5 || (y > 11 && y < 12 && x > 9 && x < 28)), cut: [] },
  discs: { name: "Two discs", cells: field(36, 24, (x, y) => Math.hypot(x - 9, y - 12) < 7.5 || Math.hypot(x - 27, y - 12) < 7.5), cut: [] },
};
/** The borders between squares of different colours that lie in the set: [x, y, upright]. `colour[y][x]` is 0 or 1. */
export function seams({ cells, cut }, colour) {
  const out = [];
  cells.forEach((row, y) => row.forEach((c, x) => {
    if (!c) return;
    if (row[x + 1] && !cut.includes(x + 1) && colour[y][x] !== colour[y][x + 1]) out.push([x + 1, y, true]);
    if (cells[y + 1]?.[x] && colour[y][x] !== colour[y + 1][x]) out.push([x, y + 1, false]);
  }));
  return out;
}
export function paintWords(set, colour, n) {
  const used = new Set(set.cells.flatMap((row, y) => row.flatMap((c, x) => (c ? [colour[y][x]] : []))));
  if (used.size < 2) return "Only one colour is used.";
  return n ? "Both colours are used. On the gold seam there are points that have no neighbourhood in their own colour." : "Both colours are used, and each point has a neighbourhood in its own colour. So this set is not in one piece.";
}
