// What the pieces show and what check.mjs tests, without any drawing.
const range = (n) => [...Array(n).keys()];

// ---- the hall: 3 wide and 4 long, measured from its middle
export const hall = { w: 3, l: 4 };
/** One step in the hall. Whoever goes through a door comes in on the opposite side, with the rule "mirror" turned over. */
export const step = (rule, me, dx, dy) => {
  let { x, y, hand } = me;
  x += dx;
  y += dy;
  if (x > hall.w / 2) x -= hall.w;
  if (x < -hall.w / 2) x += hall.w;
  const out = y > hall.l / 2 ? 1 : y < -hall.l / 2 ? -1 : 0;
  if (out) {
    y -= out * hall.l;
    if (rule === "mirror") (x = -x), (hand = -hand);
  }
  return { x, y, hand };
};
/** The picture of a place in the copy (a, b) of the hall. */
export const image = (rule, me, a, b) => {
  const flip = rule === "mirror" && b % 2 !== 0 ? -1 : 1;
  return { x: flip * me.x + hall.w * a, y: me.y + hall.l * b, hand: flip * me.hand };
};
/** All pictures up to the distance R, without the place itself, and those that no nearer one hides. */
export const pictures = (R) => {
  const all = [], gcd = (a, b) => (b ? gcd(b, a % b) : Math.abs(a)), m = Math.ceil(R / 3);
  for (let a = -m; a <= m; a++) for (let b = -m; b <= m; b++) if ((a || b) && 9 * a * a + 16 * b * b <= R * R) all.push([a, b]);
  return { all, seen: all.filter(([a, b]) => gcd(a, b) === 1) };
};

// ---- nets: rooms with a place on the paper, and corridors [from, to, bend]
const round = (n, r, c = [0, 0], turn = -90) => range(n).map((i) => { const a = ((turn + (360 * i) / n) * Math.PI) / 180; return [c[0] + r * Math.cos(a), c[1] + r * Math.sin(a)]; });
export const nets = {
  four: { name: "Four rooms", rooms: [...round(3, 85), [0, 0]], roads: [[0, 1], [1, 2], [2, 0], [0, 3], [1, 3], [2, 3]] },
  tail: { name: "A ring with a tail", rooms: [[-70, -45], [-70, 45], [5, 0], [85, 0]], roads: [[0, 1], [1, 2], [2, 0], [2, 3]] },
  two: { name: "Two rooms", rooms: [[-65, 0], [35, 0]], roads: [[0, 1, 36], [0, 1, -36], [1, 1]] },
};
/** The doors of each room: [corridor, room behind it, which end]. A corridor back into its own room has two doors. */
export const doors = (net) => net.rooms.map((_, x) => net.roads.flatMap(([u, v], k) => [...(u === x ? [[k, v, 0]] : []), ...(v === x ? [[k, u, 1]] : [])]));
/** All walks of at most r corridors from the room x that never turn back on the spot, as a tree. */
export const unfold = (net, x, r) => {
  const D = doors(net), list = [{ room: x, up: -1, depth: 0, from: null }];
  for (let i = 0; i < list.length; i++) {
    const w = list[i];
    if (w.depth === r) continue;
    D[w.room].forEach(([k, y, end]) => {
      if (w.from && w.from[0] === k && w.from[1] === end) return;
      list.push({ room: y, up: i, depth: w.depth + 1, from: [k, 1 - end], road: k });
    });
  }
  return list;
};
/** The kinds of the rooms after r steps, numbered in the order in which they appear. */
export const kinds = (net, r) => {
  const D = doors(net);
  let kind = net.rooms.map(() => 0);
  for (let s = 0; s < r; s++) {
    const names = new Map();
    kind = D.map((d) => {
      const key = d.map(([, y]) => kind[y]).sort((a, b) => a - b).join(",");
      if (!names.has(key)) names.set(key, names.size);
      return names.get(key);
    });
  }
  return kind;
};
const ring6 = round(6, 52, [-120, 0]), ring3 = round(3, 40, [110, 0]);
export const towns = {
  row: { name: "A row", rooms: range(9).map((i) => [-200 + 50 * i, 0]), roads: range(8).map((i) => [i, i + 1]) },
  town: { name: "A town", rooms: [[-190, 0], [-110, -60], [-110, 60], [-30, -60], [-30, 60], [50, 0], [130, -60], [130, 60], [200, -60]], roads: [[0, 1], [0, 2], [1, 3], [2, 4], [3, 5], [4, 5], [5, 6], [5, 7], [6, 8], [1, 2]] },
  worlds: {
    name: "Two worlds",
    rooms: [...ring6, [-120, -104], [-120, 104], ...ring3, [110, -92]],
    roads: [...range(6).map((i) => [i, (i + 1) % 6]), [0, 6], [3, 7], [8, 9], [9, 10], [10, 8], [8, 11]],
  },
};

// ---- the cube over four rooms, each joined to each other one
export const below = (corner) => Math.min(corner, 7 - corner);
export const follow = (corner, room) => [1, 2, 4].map((c) => corner ^ c).find((c) => below(c) === room);
export const cube = { rooms: range(8).map((v) => { const s = v & 4 ? 42 : 100; return [v & 1 ? s : -s, v & 2 ? s : -s]; }), roads: range(8).flatMap((v) => [1, 2, 4].filter((c) => !(v & c)).map((c) => [v, v | c])) };

// ---- two walkers: the cube with its three directions, and two groups of three with three colours
export const go = ([x, u], c) => [x ^ (1 << c), u < 3 ? 3 + ((u + c) % 3) : (u - 3 - c + 3) % 3];
export const day = (corner) => [1, 2, 4].filter((c) => corner & c).length % 2 === 0;
export const groups = { rooms: [...range(3).map((i) => [-85 + 85 * i, -75]), ...range(3).map((i) => [-85 + 85 * i, 75])], roads: range(3).flatMap((c) => range(3).map((i) => [i, 3 + ((i + c) % 3), c])) };

// ---- solids: corners on a ball, edges between nearest corners, and a number for each pair of opposite corners
const PHI = (1 + Math.sqrt(5)) / 2;
const signs = (p) => p.reduce((l, v) => l.flatMap((q) => (v ? [[...q, v], [...q, -v]] : [[...q, 0]])), [[]]);
const turns = ([a, b, c]) => [[a, b, c], [b, c, a], [c, a, b]];
const solid = (name, corners) => {
  const pts = corners.map((p) => { const r = Math.hypot(...p); return p.map((v) => v / r); }), dist = (p, q) => Math.hypot(...p.map((v, i) => v - q[i]));
  const near = Math.min(...pts.slice(1).map((q) => dist(pts[0], q))), roads = [];
  pts.forEach((p, i) => pts.forEach((q, j) => i < j && dist(p, q) < near + 1e-6 && roads.push([i, j])));
  const opposite = pts.map((p) => pts.findIndex((q) => dist(p, q.map((v) => -v)) < 1e-6)), number = [];
  let n = 0;
  pts.forEach((_, i) => (number[i] = opposite[i] < i ? number[opposite[i]] : (n += 1)));
  return { name, pts, roads, opposite, number, pairs: n };
};
export const solids = {
  twelve: solid("Dodecahedron", [...signs([1, 1, 1]), ...turns([0, 1 / PHI, PHI]).flatMap(signs)]),
  twenty: solid("Icosahedron", turns([0, 1, PHI]).flatMap(signs)),
};
export const spin = ([x, y, z], a, b) => {
  const [c, s, d, e] = [Math.cos(a), Math.sin(a), Math.cos(b), Math.sin(b)], X = c * x + s * z, Z = c * z - s * x;
  return [X, d * y - e * Z, e * y + d * Z];
};

// ---- the ring and the skewer along the x-axis
export const ringAt = (u, v) => { const r = 1 + 0.42 * Math.cos(v); return [r * Math.cos(u), 0.42 * Math.sin(v), r * Math.sin(u)]; };
export const halfTurn = ([x, y, z], a) => [x, Math.cos(a) * y - Math.sin(a) * z, Math.sin(a) * y + Math.cos(a) * z];
