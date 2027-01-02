// What the pieces calculate. No drawing here, so that check.mjs can test it.
export const left = (x, m) => ((x % m) + m) % m;
export const upto = (n) => Array.from({ length: n }, (_, i) => i);
export const gcd = (a, b) => (b ? gcd(b, a % b) : Math.abs(a));
export const moves = (n) => (n ? moves(n - 1).flatMap((p) => upto(n).map((i) => [...p.slice(0, i), n - 1, ...p.slice(i)])) : [[]]);

// expressions: lists of [coefficient, powers of the letters]
const term = (c, ...powers) => [c, powers];
export const EXPRESSIONS = [
  ["$x_1x_2 + x_3x_4$", [term(1, 1, 1, 0, 0), term(1, 0, 0, 1, 1)]],
  ["$x_1$", [term(1, 1, 0, 0, 0)]],
  ["$x_1 + x_2$", [term(1, 1, 0, 0, 0), term(1, 0, 1, 0, 0)]],
  ["$x_1x_2x_3x_4$", [term(1, 1, 1, 1, 1)]],
  ["$x_1x_2^2 + x_2x_3^2 + x_3x_1^2$", [term(1, 1, 2, 0, 0), term(1, 0, 1, 2, 0), term(1, 2, 0, 1, 0)]],
  ["$x_1x_2^2$", [term(1, 1, 2, 0, 0)]],
  ["$x_1x_2^2 + x_2x_3^2 + x_3x_4^2 + x_4x_1^2$", [term(1, 1, 2, 0, 0), term(1, 0, 1, 2, 0), term(1, 0, 0, 1, 2), term(1, 2, 0, 0, 1)]],
  ["$x_1x_2^2x_3^3$", [term(1, 1, 2, 3, 0)]],
  ["$(x_1 - x_2)(x_1 - x_3)(x_1 - x_4)(x_2 - x_3)(x_2 - x_4)(x_3 - x_4)$", null],
];
const times = (p, q) => {
  const sum = new Map();
  for (const [c, e] of p) for (const [d, f] of q) {
    const k = e.map((x, i) => x + f[i]).join();
    sum.set(k, (sum.get(k) ?? 0) + c * d);
  }
  return [...sum].filter(([, c]) => c).map(([k, c]) => [c, k.split(",").map(Number)]);
};
export const differences = (n) => {
  let p = [[1, Array(n).fill(0)]];
  for (let i = 0; i < n; i++) for (let j = i + 1; j < n; j++) p = times(p, [i, j].map((k, s) => [s ? -1 : 1, upto(n).map((l) => +(l === k))]));
  return p;
};
EXPRESSIONS.at(-1)[1] = differences(4);
const name = (p) => p.map(([c, e]) => `${c}:${e}`).sort().join(" ");
export const moved = (p, g) => p.map(([c, e]) => [c, e.reduce((f, x, i) => ((f[g[i]] = x), f), [])]);
/** All values of an expression: [expression, from how many moves]. */
export const values = (p, n = p[0][1].length) => {
  const seen = new Map();
  for (const g of moves(n)) {
    const q = moved(p, g), k = name(q);
    if (seen.has(k)) seen.get(k)[1]++;
    else seen.set(k, [q, 1]);
  }
  return [...seen.values()];
};
export const spelt = (p) =>
  p.map(([c, e]) => [c, e.map((x, i) => (x ? `x_${i + 1}${x > 1 ? `^${x}` : ""}` : "")).join("")]).sort((a, b) => (a[1] < b[1] ? -1 : 1)).map(([c, t], i) => `${c < 0 ? "-" : i ? "+" : ""}${Math.abs(c) > 1 ? Math.abs(c) : ""}${t}`).join(" ");

// five letters round a circle: the pentagon and its star
export const couple = (at) => {
  const pairs = (s) => at.map((x, i) => [x, at[(i + s) % 5]].sort().join("")).sort().join(" ");
  return [pairs(1), pairs(2)].sort().join(" | ");
};

// houses: a[i] and b[i] are the rooms behind the doors of the room i
export const reach = (a, b) => {
  const order = [0], back = (p) => p.reduce((q, j, i) => ((q[j] = i), q), []), doors = [a, b, back(a), back(b)];
  for (const i of order) for (const d of doors) if (!order.includes(d[i])) order.push(d[i]);
  return order;
};
/** The house with names in the order in which one finds the rooms. Two houses have the same ways from the first room exactly if these are equal. */
export const plan = (a, b) => {
  const order = reach(a, b), to = (p) => order.map((i) => order.indexOf(p[i]));
  return JSON.stringify([to(a), to(b)]);
};
export const houses = (n) => {
  const out = new Set();
  for (const a of moves(n)) for (const b of moves(n)) if (reach(a, b).length === n) out.add(plan(a, b));
  return out.size;
};
/** A green tree, and for each other door the word of its round, read from the right. Capital letters are doors used backwards. */
export const rounds = (a, b) => {
  const n = a.length, doors = [..."ab"].flatMap((l) => upto(n).map((i) => ({ l, from: i, to: (l === "a" ? a : b)[i] }))), way = { 0: "" }, green = [];
  for (const i of [0, ...Array(n * n).fill().flatMap(() => upto(n))]) {
    if (!(i in way)) continue;
    for (const d of doors) {
      if (d.from === i && !(d.to in way)) (way[d.to] = d.l + way[i]), green.push(d);
      else if (d.to === i && !(d.from in way)) (way[d.from] = d.l.toUpperCase() + way[i]), green.push(d);
    }
  }
  const undo = (w) => [...w].reverse().map((l) => (l === l.toLowerCase() ? l.toUpperCase() : l.toLowerCase())).join("");
  const short = (w) => [...w].reduce((s, l) => (s.at(-1) === undo(l) ? s.slice(0, -1) : s + l), "");
  return { doors, green, rounds: doors.filter((d) => !green.includes(d)).map((d) => ({ d, word: short(undo(way[d.to]) + d.l + way[d.from]) })) };
};
export const walk = (word, a, b, start = 0) => {
  const back = (p) => p.reduce((q, j, i) => ((q[j] = i), q), []), go = { a, b, A: back(a), B: back(b) };
  return [...word].reverse().reduce((r, l) => [...r, go[l][r.at(-1)]], [start]);
};
export const factorial = (n) => (n ? n * factorial(n - 1) : 1);
export const subgroups = (n) => {
  const s = [0];
  for (let m = 1; m <= n; m++) {
    let rest = factorial(m) ** 2;
    for (let k = 1; k < m; k++) rest -= ((s[k] * factorial(m - 1)) / factorial(m - k)) * factorial(m - k) ** 2;
    s[m] = rest / factorial(m - 1);
  }
  return s.slice(1);
};

// rows of numbers [step, remainder]
export const taken = (rows, x) => rows.filter(([m, a]) => left(x - a, m) === 0).length;
export const common = (rows) => rows.reduce((n, [m]) => (n * m) / gcd(n, m), 1);
/** What a few rows take. If k rows take 2^k numbers that follow each other, they take all (Crittenden and Vanden Eynden, 1970), so nothing as long as the common step has to be gone through. */
export const judge = (rows) => {
  const N = common(rows);
  return {
    N,
    free: upto(2 ** rows.length).some((x) => !taken(rows, x)),
    twice: rows.some(([m, a], i) => rows.slice(0, i).some(([k, b]) => left(a - b, gcd(m, k)) === 0)),
    share: rows.reduce((s, [m]) => s + N / m, 0),
  };
};

// cells in the plane
export const area = ([a, b], [c, d]) => Math.abs(a * d - b * c);
/** A name for the lot of a point, a pair written as "s,t". The number of the lot that the piece shows is the place of this name in the list of `lots`. */
export const lot = (v, w, [x, y]) => {
  const D = v[0] * w[1] - v[1] * w[0], N = Math.abs(D), s = left(Math.sign(D) * (x * w[1] - y * w[0]), N), t = left(Math.sign(D) * (v[0] * y - v[1] * x), N);
  return `${s},${t}`;
};
export const lots = (v, w) => {
  const seen = [];
  const N = area(v, w);
  for (let r = 0; seen.length < N; r++) for (let x = 0; x <= r; x++) for (let y = 0; y <= r; y++) if (Math.max(x, y) === r) {
    const k = lot(v, w, [x, y]);
    if (!seen.includes(k)) seen.push(k);
  }
  return seen;
};
export const generates = (jumps) => {
  // the index of the subgroup generated by whole vectors: the common divisor of all areas; 0 if they all lie on one line, and then the index is infinite
  let g = 0;
  for (const v of jumps) for (const w of jumps) g = gcd(g, area(v, w));
  return g;
};

// four squares
export const seed = (p) => {
  for (let a = 0; a < p; a++) for (let b = 0; b <= a; b++) if ((a * a + b * b + 1) % p === 0) return [a, b];
};
export const inside = ([x, y, z, w], [a, b], p) => left(z - a * x - b * y, p) === 0 && left(w - b * x + a * y, p) === 0;
/** Pairs of points of the box in one lot: for each multiple of p that occurs as the sum of the squares of their difference, up to three with different differences. */
export const pairs = (p) => {
  const [a, b] = seed(p), s = Math.floor(Math.sqrt(p)), seen = new Map(), box = upto(s + 1), out = [];
  for (const x of box) for (const y of box) for (const z of box) for (const w of box) {
    const k = `${left(z - a * x - b * y, p)},${left(w - b * x + a * y, p)}`, two = [x, y, z, w];
    for (const one of seen.get(k) ?? []) {
      const d = two.map((t, i) => t - one[i]), m = sum(d) / p;
            const same = (out[m] ??= []);
      if (same.length < 3 && !same.some((f) => String(f.d) === String(d))) same.push({ s, one, two, d });
    }
    seen.set(k, [...(seen.get(k) ?? []), two]);
  }
    return out.filter(Boolean).flat();
};
export const sum = (v) => v.reduce((s, x) => s + x * x, 0);
export const repair = (v, p) => {
  const k = sum(v) / p;
  if (k === 1) return v.map(Math.abs);
  if (k === 2) {
    const [x, y, z, w] = [...v].sort((s, t) => left(s, 2) - left(t, 2));
    return [(x + y) / 2, (x - y) / 2, (z + w) / 2, (z - w) / 2].map(Math.abs);
  }
  const w = v.find((x) => x % 3 === 0), i = v.indexOf(w), [x, y, z] = v.filter((_, j) => j !== i).map((t) => (left(t, 3) === 1 ? t : -t));
  return [x + y + z, w + x - y, w + y - z, w + z - x].map((t) => Math.abs(t / 3));
};
