// What the pieces calculate. No drawing here, so that it can be tested.

export const many = (n, one, more = `${one}s`) => `${n === 1 ? "One" : n} ${n === 1 ? one : more}`;

// ---- a device on a closed track: heights at eight places, joined without corners
export const between = (h, t) => {
  const u = (((t % 1) + 1) % 1) * h.length, i = Math.floor(u) % h.length, s = u - Math.floor(u), k = (1 - Math.cos(Math.PI * s)) / 2;
  return h[i] * (1 - k) + h[(i + 1) % h.length] * k;
};
// the places with a given reading
export const placesAt = (h, level) => {
  const out = [], n = h.length;
  h.forEach((a, i) => {
    const b = h[(i + 1) % n];
    if (a === level) out.push(i / n);
    if ((a - level) * (b - level) < 0) out.push((i + Math.acos(1 - (2 * (level - a)) / (b - a)) / Math.PI) / n);
  });
  return out;
};
// the numbers i for which the device shows the level all the way from the place i to the next one
export const stretches = (h, level) => h.flatMap((a, i) => (a === level && h[(i + 1) % h.length] === level ? [i] : []));
export const heightWords = (h, level) => {
  const lo = Math.min(...h), hi = Math.max(...h), n = placesAt(h, level).length;
  if (lo === hi) return level === lo ? "The device shows the same everywhere." : "The device never shows this. It shows the same everywhere.";
  if (!n) return "The device never shows this number.";
  if (stretches(h, level).length) return `The device shows ${Math.round(level)} along a whole stretch. So infinitely many places have this reading.`;
  return `The device shows ${Math.round(level)} at ${n === 1 ? "one place" : `${n} places`}.${n === 1 ? (level === lo ? " It is the least reading." : level === hi ? " It is the greatest reading." : "") : ""}`;
};

// ---- two readings, one after the other
export const delayed = (theta, alpha) => [Math.cos(theta), Math.cos(theta + alpha)];
const two = (x) => x.toFixed(2).replace("-", "−");
export const delayWords = (theta, alpha) => {
  const [u, v] = delayed(theta, alpha), flat = Math.abs(Math.sin(alpha)) < 1e-9;
  return `Rounded to two decimals the first reading is ${two(u)}, the second ${two(v)}. ${flat ? "The second one says nothing new." : "The two exact readings together belong to one place only."}`;
};

// ---- networks in space and their photographs
export const networks = {
  five: { name: "Five towns", towns: [[-1, -0.35, 0.3], [0.1, 1, -0.2], [0.95, -0.2, 0.55], [-0.3, -0.75, -0.85], [0.25, 0.2, 1.05]], bridges: [[0, 1], [0, 2], [0, 3], [0, 4], [1, 2], [1, 3], [1, 4], [2, 3], [2, 4], [3, 4]] },
  wells: { name: "Three houses and three wells", towns: [[-1, 0.5, 0.2], [-0.1, 0.95, -0.6], [0.95, 0.35, 0.5], [-0.8, -0.6, -0.4], [0.15, -0.95, 0.75], [0.9, -0.5, -0.7]], bridges: [0, 1, 2].flatMap((a) => [3, 4, 5].map((b) => [a, b])) },
};
export const photograph = (towns, turn, tip) =>
  towns.map(([x, y, z]) => {
    const u = x * Math.cos(turn) + z * Math.sin(turn), w = -x * Math.sin(turn) + z * Math.cos(turn);
    return [u, y * Math.cos(tip) - w * Math.sin(tip), y * Math.sin(tip) + w * Math.cos(tip)];
  });
const turnOf = (a, b, c) => (b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0]);
export const meeting = (a, b, c, d) => {
  const p = turnOf(a, b, c), q = turnOf(a, b, d), r = turnOf(c, d, a), s = turnOf(c, d, b);
  if (p * q >= 0 || r * s >= 0) return null;
  const k = p / (p - q);
  return [c[0] + k * (d[0] - c[0]), c[1] + k * (d[1] - c[1])];
};
export const crossings = (flat, bridges) => bridges.flatMap(([a, b], i) => bridges.slice(i + 1).flatMap(([c, d]) => {
  if ([c, d].includes(a) || [c, d].includes(b)) return [];
  const m = meeting(flat[a], flat[b], flat[c], flat[d]);
  return m ? [m] : [];
}));
export const photoWords = (n) => (n === 0 ? "No two bridges cross on this photograph." : `On this photograph bridges cross at ${n === 1 ? "one place" : `${n} places`}.`);

// ---- four points and the bag of their distances, as squares
export const kite = [[0, 1], [4, 1], [1, 2], [1, 0]];
export const second = [[0, 0], [4, 0], [3, 1], [1, 1]];
export const squares = (p) => p.flatMap((a, i) => p.slice(i + 1).map((b) => (a[0] - b[0]) ** 2 + (a[1] - b[1]) ** 2)).sort((a, b) => a - b);
export const same = (a, b) => a.length === b.length && a.every((v, i) => v === b[i]);
// the shape is known by the bags of the single points, for the two figures at hand
const stars = (p) => p.map((a) => p.map((b) => (a[0] - b[0]) ** 2 + (a[1] - b[1]) ** 2).sort((x, y) => x - y).join(",")).sort();
export const sameShape = (p, q) => same(stars(p), stars(q));
export const root = (n) => (Number.isInteger(Math.sqrt(n)) ? String(Math.sqrt(n)) : n === 8 ? "2√2" : n === 18 ? "3√2" : n === 20 ? "2√5" : n === 12 ? "2√3" : `√${n}`);
export const shared = (a, b) => {
  const left = [...b];
  return a.filter((v) => left.includes(v) && left.splice(left.indexOf(v), 1)).length;
};
export const bagWords = (p) => {
  const n = shared(squares(p), squares(kite));
  if (n === 6) return sameShape(p, kite) ? "All six distances agree. But this is the kite itself. Look for another shape." : "All six distances agree, and it is another shape.";
  return `Your distances: ${squares(p).map(root).join(", ")}. ${n === 1 ? "One of them agrees" : `${n || "None"} of them agree`} with the kite.`;
};

// ---- stations along a road, at most one degree in each kilometre
export const highest = (st, x) => Math.min(...st.map(([a, f]) => f + Math.abs(x - a)));
export const lowest = (st, x) => Math.max(...st.map(([a, f]) => f - Math.abs(x - a)));
export const fits = (st) => st.every(([a, f], i) => st.slice(i + 1).every(([b, g]) => Math.abs(f - g) <= Math.abs(a - b) + 1e-9));
export const coneWords = (st, x) => {
  if (!fits(st)) return "Two of the stations contradict each other. Their temperatures differ by more degrees than there are kilometres between them.";
  const lo = lowest(st, x), hi = highest(st, x), d = (v) => v.toFixed(1).replace("-", "−");
  return hi - lo < 0.05 ? `At the kilometre ${x.toFixed(1)} it is exactly ${d(lo)} degrees.` : `At the kilometre ${x.toFixed(1)} it is between ${d(lo)} and ${d(hi)} degrees.`;
};

// ---- five sheets of squares: 5n cells, the sheet q leaves out the cells with the number q modulo 5
export const CELLS = 15;
export const inStreet = (x, q) => {
  // A number that differs from a line of the grid only by the rounding of the machine lies on this line, and lines belong to no street.
  const c = x * CELLS;
  return Math.abs(c - Math.round(c)) > 1e-9 && Math.floor(c) % 5 === q;
};
export const dark = (x, y, q) => !inStreet(x, q) && !inStreet(y, q);
// If the first or the last cell is a street, the point 0 or 1 is a block by itself.
export const blocks = (q) => {
  const out = q === 0 ? [[0, 0]] : [];
  let from = null;
  for (let i = 0; i <= CELLS; i++) {
    const street = i === CELLS || i % 5 === q;
    if (street && from !== null) (out.push([from / CELLS, i / CELLS]), (from = null));
    if (!street && from === null) from = i;
  }
  if ((CELLS - 1) % 5 === q) out.push([1, 1]);
  return out;
};
export const darkSheets = (x, y) => [0, 1, 2, 3, 4].filter((q) => dark(x, y, q)).length;
export const sheetWords = (x, y) => {
  const n = darkSheets(x, y);
  return `The point lies in a dark square on ${n === 5 ? "all five" : ["none", "one", "two", "three", "four"][n]} ${n === 5 ? "sheets" : "of the five sheets"}.`;
};

// ---- a table of sums: which cells follow from those that one sees
export const follow = (seen, m = 4, n = 4) => {
  const part = Array.from({ length: m + n }, (_, i) => i), find = (i) => (part[i] === i ? i : find(part[i]));
  for (const k of seen) part[find(Math.floor(k / n))] = find(m + (k % n));
  return Array.from({ length: m * n }, (_, k) => find(Math.floor(k / n)) === find(m + (k % n)));
};
export const tableWords = (seen, known) => {
  const n = known.filter(Boolean).length;
  return `You see ${seen.size === 1 ? "one cell" : `${seen.size || "no"} cells`}. ${n === 16 ? "The whole table is known." : n === seen.size ? "Nothing else follows from them." : `${n} cells are known.`}`;
};
export const hiddenRows = [3, 8, 1, 6], hiddenColumns = [4, 9, 2, 7];

// ---- the corners of a hexagon and their shadows
export const corner = (i, turn) => [Math.cos((i * Math.PI) / 3 + turn), Math.sin((i * Math.PI) / 3 + turn)];
export const shadowsAgree = (turn) => {
  const at = (r) => [0, 1, 2].map((k) => corner(2 * k + r, turn)[0]).sort((a, b) => a - b), a = at(0), b = at(1);
  const near = (list, v) => list.some((w) => Math.abs(v - w) < 1e-6);
  return a.every((v) => near(b, v)) && b.every((v) => near(a, v));
};
export const shadowWords = (deg) => (shadowsAgree((deg * Math.PI) / 180) ? "Both sets have the same shadows." : "The two sets have different shadows.");
