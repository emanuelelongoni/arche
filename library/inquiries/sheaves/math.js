// What the pieces show, without the drawing.
export const range = (n, from = 0) => Array.from({ length: n }, (_, i) => i + from);

// Three lamps on some evenings: [[a, b, c], ...]. On how many evenings are the two lamps of a pair different?
export const PAIRS = [[0, 1], [1, 2], [0, 2]];
export const differing = (rows) => PAIRS.map(([i, j]) => rows.filter((r) => r[i] !== r[j]).length);
export const lit = (rows) => [0, 1, 2].map((i) => rows.filter((r) => r[i]).length);

// Reports as sets of things. What a report shares with the others, and whether one other sees all of that.
export const shares = (sets, k) => sets[k].filter((x) => sets.some((s, i) => i !== k && s.includes(x)));
export const ear = (sets, k) => sets.length > 1 && sets.some((s, i) => i !== k && shares(sets, k).every((x) => s.includes(x)));
export const safe = (sets) => {
  if (sets.length < 2) return true;
  const k = sets.findIndex((_, i) => ear(sets, i));
  return k >= 0 && safe(sets.filter((_, i) => i !== k));
};
const corner = (k) => [380 + 150 * Math.sin((k * Math.PI) / 3), 185 - 150 * Math.cos((k * Math.PI) / 3)];
const six = Object.fromEntries(range(6).map((k) => [k + 1, corner(k)]));
export const patterns = {
  row: ["A row", { A: [110, 215], B: [290, 150], C: [470, 215], D: [650, 150] }, ["AB", "BC", "CD"]],
  ring: ["A ring", { A: corner(0), B: corner(2), C: corner(4) }, ["AB", "BC", "CA"]],
  three: ["Three corners", six, ["123", "345", "561"]],
  four: ["Four triangles", six, ["123", "345", "561", "135"]],
  star: ["Three in common", { A: [380, 55], B: [225, 300], C: [535, 300], D: [380, 205] }, ["ABD", "BCD", "CAD"]],
};

// Ridges: the direction at (x, y) is c plus half the angle to each special point, k times.
export const DEG = Math.PI / 180;
export const pictures = {
  loop: ["A loop", [[0, 0, 1]], -45, [["Round it", 0, 0, 2.3]]],
  triangle: ["A triangle", [[0, 0, -1]], 45, [["Round it", 0, 0, 2.3]]],
  circles: ["Circles", [[0, 0, 2]], 90, [["Round it", 0, 0, 2.3]]],
  finger: ["One finger", [[0.7, 0.4, 1], [-1.7, -1.1, -1]], 0, [["Round the loop", 0.7, 0.4, 1.1], ["Round the triangle", -1.7, -1.1, 1.1], ["Round both", -0.4, -0.2, 2.35]]],
  another: ["Another finger", [[0, 0.5, 2], [-2.1, -1.3, -1], [2.1, -1.3, -1]], 0, [["Round the circles", 0, 0.5, 1.2], ["Round a triangle", -2.1, -1.3, 1], ["Round everything", 0, -0.05, 2.7, 3.7]]],
};
export const direction = ([, points, c], x, y) => c * DEG + points.reduce((s, [a, b, k]) => s + (k / 2) * Math.atan2(y - b, x - a), 0);
export const onWalk = ([, a, b, r, wide = r], t) => [a + wide * Math.cos(t), b + r * Math.sin(t)];
/** By how much the direction has turned on the walk from 0 to t, followed in small steps. */
export const turned = (pic, walk, t) => {
  const n = 720, m = Math.round((t / (2 * Math.PI)) * n);
  let sum = 0, old = direction(pic, ...onWalk(walk, 0));
  for (let i = 1; i <= m; i++) {
    const now = direction(pic, ...onWalk(walk, (i / n) * 2 * Math.PI));
    let d = (now - old) % Math.PI;
    if (d > Math.PI / 2) d -= Math.PI;
    if (d < -Math.PI / 2) d += Math.PI;
    sum += d;
    old = now;
  }
  return sum;
};

// A cube that rolls: which number is on top, at the bottom, and on the four sides.
export const start = { top: 1, bottom: 6, north: 5, south: 2, east: 3, west: 4 };
export const STEP = { right: [1, 0], left: [-1, 0], up: [0, 1], down: [0, -1] };
export const roll = (c, way) =>
  ({
    right: () => ({ ...c, east: c.top, bottom: c.east, west: c.bottom, top: c.west }),
    left: () => ({ ...c, west: c.top, bottom: c.west, east: c.bottom, top: c.east }),
    up: () => ({ ...c, north: c.top, bottom: c.north, south: c.bottom, top: c.south }),
    down: () => ({ ...c, south: c.top, bottom: c.south, north: c.bottom, top: c.north }),
  })[way]();
export const same = (a, b) => Object.keys(a).every((k) => a[k] === b[k]);

// Cole and Vishkin: everybody compares with the next one.
export const firstPlace = (a, b) => {
  let i = 0;
  while (((a >> i) & 1) === ((b >> i) & 1)) i++;
  return i;
};
export const renumber = (a, b) => {
  const i = firstPlace(a, b);
  return 2 * i + ((a >> i) & 1);
};
export const round = (xs) => xs.map((a, i) => renumber(a, xs[(i + 1) % xs.length]));
export const dice = (seed) => () => {
  seed = (seed + 0x6d2b79f5) | 0;
  let t = Math.imul(seed ^ (seed >>> 15), 1 | seed);
  t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
  return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
};
export const seats = (n, below, random) => {
  const got = new Set();
  while (got.size < n) got.add(Math.floor(random() * below));
  return [...got];
};

// Rules for windows of two: a colour for each pair x < y; the pairs (x, y) and (y, z) must differ.
export const cells = (n) => range(n, 1).flatMap((x) => range(n - x, x + 1).map((y) => [x, y]));
export const clashes = (n, colour) => cells(n).flatMap(([x, y]) => range(n - y, y + 1).filter((z) => colour(x, y) === colour(y, z)).map((z) => [x, y, z]));
