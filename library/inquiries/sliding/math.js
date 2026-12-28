// The mathematics of the pieces, without a page.

/** A net: for each place the places that lines lead to. */
export const net = (n, lines) => {
  const near = Array.from({ length: n }, () => []);
  for (const [a, b] of lines) near[a].push(b), near[b].push(a);
  return near;
};
export const frameLines = (rows, cols) => {
  const out = [];
  for (let r = 0; r < rows; r++) for (let c = 0; c < cols; c++) {
    if (c + 1 < cols) out.push([r * cols + c, r * cols + c + 1]);
    if (r + 1 < rows) out.push([r * cols + c, (r + 1) * cols + c]);
  }
  return out;
};
/** A position is a list: which thing lies on each place, 0 is the hole. */
export const holeAt = (pos) => pos.indexOf(0);
export const slide = (pos, near, place) => {
  const h = holeAt(pos);
  if (!near[h].includes(place)) return null;
  const next = [...pos];
  next[h] = pos[place];
  next[place] = 0;
  return next;
};
/** The hole walks over these places, one after the other. */
export const walk = (pos, near, way) => way.reduce((p, v) => slide(p, near, v), pos);
/** The number of slides from `start` to every position that can be reached. */
export function reach(near, start) {
  const far = new Map([[start.join(), 0]]);
  for (let list = [start]; list.length; ) {
    const next = [];
    for (const pos of list)
      for (const v of near[holeAt(pos)]) {
        const p = slide(pos, near, v);
        if (!far.has(p.join())) far.set(p.join(), far.get(pos.join()) + 1), next.push(p);
      }
    list = next;
  }
  return far;
}
export const home = (far, hole) => [...far.keys()].filter((k) => k.split(",")[hole] === "0").length;

/** The rings of arrows of a permutation, given as the list of goals. */
export function rings(goal) {
  const seen = new Set(), out = [];
  goal.forEach((_, i) => {
    if (seen.has(i)) return;
    const ring = [];
    for (let j = i; !seen.has(j); j = goal[j]) seen.add(j), ring.push(j);
    out.push(ring);
  });
  return out;
}
/** Is the arrangement `b` made from `a` by an even number of swaps? */
export const even = (a, b) => (a.length - rings(a.map((x) => b.indexOf(x))).length) % 2 === 0;

// Pegs
export const board = (french = false) => {
  const out = [];
  for (let y = 3; y >= -3; y--) for (let x = -3; x <= 3; x++) if (Math.abs(x) <= 1 || Math.abs(y) <= 1 || (french && Math.abs(x) === 2 && Math.abs(y) === 2)) out.push([x, y]);
  return out;
};
const DIRS = [[1, 0], [-1, 0], [0, 1], [0, -1]];
export const jumps = (places, pegs) => {
  const out = [], on = new Set(places.map(String));
  for (const [x, y] of places)
    for (const [i, j] of DIRS) {
      const a = `${x},${y}`, b = `${x + i},${y + j}`, c = `${x + 2 * i},${y + 2 * j}`;
      if (on.has(c) && pegs.has(a) && pegs.has(b) && !pegs.has(c)) out.push([a, b, c]);
    }
  return out;
};
export const jump = (pegs, [a, b, c]) => {
  const next = new Set(pegs);
  next.delete(a), next.delete(b), next.add(c);
  return next;
};
/** Four free marks give a pattern on the small square; it repeats after three steps. */
export function pattern([p, q, r, s]) {
  const m = [[p, q, p ^ q], [r, s, r ^ s], [p ^ r, q ^ s, p ^ q ^ r ^ s]];
  const at = (t) => (((t + 1) % 3) + 3) % 3;
  return (x, y) => m[at(-y)][at(x)] === 1;
}
export const marked = (pat, pegs) => [...pegs].filter((k) => pat(...k.split(",").map(Number))).length;
/** A game from the empty middle to one peg in the middle: from, over, to. */
export const GAME = [["0,2", "0,1", "0,0"], ["-2,1", "-1,1", "0,1"], ["-1,3", "-1,2", "-1,1"], ["1,3", "0,3", "-1,3"], ["0,1", "-1,1", "-2,1"], ["-3,1", "-2,1", "-1,1"], ["1,1", "1,2", "1,3"], ["3,1", "2,1", "1,1"], ["-1,0", "-1,1", "-1,2"], ["-1,3", "-1,2", "-1,1"], ["-3,0", "-2,0", "-1,0"], ["-1,0", "-1,1", "-1,2"], ["1,0", "0,0", "-1,0"], ["3,0", "2,0", "1,0"], ["1,0", "1,1", "1,2"], ["1,3", "1,2", "1,1"], ["-1,-1", "-1,0", "-1,1"], ["-1,2", "-1,1", "-1,0"], ["-3,-1", "-2,-1", "-1,-1"], ["0,-1", "-1,-1", "-2,-1"], ["1,-2", "1,-1", "1,0"], ["3,-1", "2,-1", "1,-1"], ["-1,-3", "-1,-2", "-1,-1"], ["-1,0", "-1,-1", "-1,-2"], ["1,-3", "0,-3", "-1,-3"], ["-1,-3", "-1,-2", "-1,-1"], ["-2,-1", "-1,-1", "0,-1"], ["0,-1", "1,-1", "2,-1"], ["1,1", "1,0", "1,-1"], ["2,-1", "1,-1", "0,-1"], ["0,-2", "0,-1", "0,0"]];

// The net with seven places: x is 0, then a, b1, b2, y, c2, c1.
export const SEVEN = { lines: [[0, 1], [1, 4], [0, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 0]], names: ["", "∞", "0", "1", "2", "3", "4"] };
const INF = 5, inv5 = [0, 1, 3, 2, 4], m5 = (x) => ((x % 5) + 5) % 5;
/** The value of (az + b)/(cz + d) modulo 5; 5 stands for infinity. */
export function fraction([a, b, c, d], z) {
  const [top, low] = z === INF ? [m5(a), m5(c)] : [m5(a * z + b), m5(c * z + d)];
  return low === 0 ? INF : m5(top * inv5[low]);
}
export function cross(...z) {
  const dif = (i, j) => (z[i] === INF || z[j] === INF ? 1 : m5(z[i] - z[j]));
  return m5(dif(3, 1) * dif(2, 0) * inv5[m5(dif(3, 0) * dif(2, 1))]);
}

// Symmetric maps of the circle. The angle of the image, in full turns, for the time t.
export const angle = (extra, wave, t) => {
  const part = Math.floor(t * 5 + 1e-9), s = t * 5 - part;
  return (part + s) * (0.2 + extra) + wave * Math.sin(2 * Math.PI * s);
};
export const degree = (extra) => 1 + 5 * extra;
/** The image of e^{2 pi i t} under (1-s)z + s z^6. */
export const between = (s, t) => {
  const a = 2 * Math.PI * t;
  return [(1 - s) * Math.cos(a) + s * Math.cos(6 * a), (1 - s) * Math.sin(a) + s * Math.sin(6 * a)];
};
export const roundsAt = (s) => {
  let sum = 0, [x, y] = between(s, 0);
  for (let i = 1; i <= 2000; i++) {
    const [u, v] = between(s, i / 2000);
    sum += Math.atan2(x * v - y * u, x * u + y * v);
    [x, y] = [u, v];
  }
  return Math.round(sum / (2 * Math.PI));
};
export const zerosAt = (s) => {
  if (s <= 0) return [];
  const r = ((1 - s) / s) ** 0.2;
  return [0, 1, 2, 3, 4].map((j) => [r * Math.cos((Math.PI * (1 + 2 * j)) / 5), r * Math.sin((Math.PI * (1 + 2 * j)) / 5)]);
};

// Lens spaces
export const gcd = (a, b) => (b ? gcd(b, a % b) : a);
export const units = (p) => Array.from({ length: p - 1 }, (_, i) => i + 1).filter((q) => gcd(q, p) === 1);
export const reciprocal = (q, p) => units(p).find((r) => (q * r) % p === 1);
export const family = (q, p) => {
  const r = reciprocal(q, p);
  return [...new Set([q, p - q, r, p - r])].sort((a, b) => a - b);
};
export const families = (p) => {
  const seen = new Set(), out = [];
  for (const q of units(p)) if (!seen.has(q)) out.push(family(q, p)), family(q, p).forEach((x) => seen.add(x));
  return out;
};
export const squares = (p) => [...new Set(units(p).flatMap((k) => [(k * k) % p, p - ((k * k) % p)]))].sort((a, b) => a - b);
/** Can the squares exclude that q and r give the same space? */
export const excluded = (q, r, p) => !squares(p).includes((q * reciprocal(r, p)) % p);

// The knot with four crossings. At each crossing: the upper arc, then the two lower ones.
export const CROSSINGS = [[0, 1, 2], [1, 2, 3], [2, 3, 0], [3, 0, 1]];
export const fits = (arcs, n, [u, a, b]) => (2 * arcs[u] - arcs[a] - arcs[b]) % n === 0;
export function colourings(n, crossings = CROSSINGS, arcs = 4) {
  let count = 0;
  for (let k = 0; k < n ** arcs; k++) count += crossings.every((c) => fits(Array.from({ length: arcs }, (_, i) => Math.floor(k / n ** i) % n), n, c));
  return count;
}

/** The knot as a curve in space, seen from above: where it crosses itself, and the four arcs between the dives. */
export function drawing(steps = 1440) {
  const at = (t) => [(2 + Math.cos(2 * t)) * Math.cos(3 * t), (2 + Math.cos(2 * t)) * Math.sin(3 * t)], high = (t) => Math.sin(4 * t);
  const time = (i) => ((2 * Math.PI) * (i + 0.37)) / steps, pts = Array.from({ length: steps + 1 }, (_, i) => at(time(i)));
  const meets = [];
  for (let i = 0; i < steps; i++)
    for (let j = i + 2; j < steps; j++) {
      const [a, b, c, d] = [pts[i], pts[i + 1], pts[j], pts[j + 1]];
      if (Math.abs(a[0] - c[0]) + Math.abs(a[1] - c[1]) > 0.2) continue;
      const u = [b[0] - a[0], b[1] - a[1]], v = [d[0] - c[0], d[1] - c[1]], w = [c[0] - a[0], c[1] - a[1]], det = u[0] * v[1] - u[1] * v[0];
      const s = (w[0] * v[1] - w[1] * v[0]) / det, r = (w[0] * u[1] - w[1] * u[0]) / det;
      if (s >= 0 && s < 1 && r >= 0 && r < 1 && !(i === 0 && j === steps - 1)) meets.push({ at: [a[0] + s * u[0], a[1] + s * u[1]], times: [i, j], up: high(time(i)) > high(time(j)) ? 0 : 1 });
    }
  const dives = meets.map((m) => m.times[1 - m.up]).sort((a, b) => a - b);
  const arcOf = (i) => (dives.filter((d) => d < i).length + dives.length - 1) % dives.length;
  // arc k runs from dive k to the next one
  const gap = Math.round(steps / 95);
  const raw = dives.map((d, k) => {
    const end = dives[(k + 1) % dives.length] + (k + 1 === dives.length ? steps : 0), points = [];
    for (let i = d + gap; i <= end - gap; i++) points.push(pts[i % steps]);
    return { points, label: points[Math.round(points.length * 0.27)] };
  });
  const crossings = meets.map((m) => {
    const low = m.times[1 - m.up], k = dives.indexOf(low);
    return { at: m.at, upper: arcOf(m.times[m.up]), lower: [(k + dives.length - 1) % dives.length, k] };
  });
  return { crossings, arcs: raw };
}
