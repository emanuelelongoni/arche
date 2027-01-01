// The mathematics behind the pieces, without a page, so that check.mjs can test it.

// ---- Two numbers: a adds the second to the first, b the first to the second. Capitals undo.
export const step = (s, [x, y], m = 1) => (s === "a" ? [x + m * y, y] : s === "A" ? [x - m * y, y] : s === "b" ? [x, y + m * x] : [x, y - m * x]);
/** Histories are written from the last step back, so the last letter acts first. */
export const run = (word, p, m = 1) => [...word].reverse().reduce((q, s) => step(s, q, m), p);
export const gcd = (a, b) => (b ? gcd(b, a % b) : Math.abs(a));
/** The only history of two positive whole numbers whose greatest common divisor is 1, from (1, 1), the last step first. */
export const past = (x, y) => {
  let w = "";
  while (x !== y) if (x > y) ((x -= y), (w += "a")); else ((y -= x), (w += "b"));
  return w;
};
/** What the first piece says when a pair is tried. */
export const goalSays = ([x, y], [u, v]) => (x === u && y === v ? "There it is." : x > u || y > v ? "Too far: a number never gets smaller again. Take steps back." : "");

// ---- Bricks: two rows built from the same bricks
/** What sticks out of the longer row, or null if the rows disagree somewhere. */
export const over = (top, low) => (top.startsWith(low) ? top.slice(low.length) : low.startsWith(top) ? low.slice(top.length) : null);
/** A shortest text that can be read in two ways, as two lists of numbers of bricks, or null. The first two bricks are different words, so a brick that is given twice counts once. */
export const twice = (bricks) => {
  const seen = new Set(), row = [];
  bricks.forEach((u, i) => bricks.forEach((v, j) => { if (i < j && u !== v && over(u, v) !== null) row.push([[i], [j]]); }));
  const text = (l) => l.map((i) => bricks[i]).join("");
  while (row.length) {
    row.sort((p, q) => Math.max(...p.map((l) => text(l).length)) - Math.max(...q.map((l) => text(l).length)));
    const [p, q] = row.shift(), s = text(p), t = text(q), rest = over(s, t);
    if (rest === "") return [p, q];
    if (seen.has(rest)) continue;
    seen.add(rest);
    bricks.forEach((_, i) => { const n = s.length < t.length ? [[...p, i], q] : [p, [...q, i]]; if (over(text(n[0]), text(n[1])) !== null) row.push(n); });
  }
  return null;
};
/** The remnants that can stick out if the first two bricks are different and the shorter row always gets the next brick (Sardinas and Patterson). */
export const remnants = (bricks) => {
  const out = new Set(), todo = [];
  const add = (r) => { if (r !== null && !out.has(r)) (out.add(r), todo.push(r)); };
  bricks.forEach((u) => bricks.forEach((v) => u !== v && add(over(u, v))));
  while (todo.length) { const r = todo.pop(); if (r) for (const b of bricks) add(over(r, b)); }
  return [...out];
};
/** For two bricks that are not empty: the longest word of which both are repetitions, of length gcd(|u|, |v|), or null if there is none. */
export const root = (u, v) => { const w = u.slice(0, gcd(u.length, v.length)); return u + v === v + u ? w : null; };

// ---- Two machines on the line: D multiplies by l, T multiplies by m and adds 1
export const frac = (n, d = 1n) => { let [a, b] = [n < 0n ? -n : n, d]; while (b) [a, b] = [b, a % b]; return [n / a, d / a]; };
/** Words are written from the last step back. The result is x -> slope x + shift, with exact fractions [n, d]. */
export const machine = (word, l, m) => {
  let s = [1n, 1n], c = [0n, 1n];
  for (const t of [...word].reverse()) {
    const k = t === "D" ? l : m;
    s = frac(s[0] * k[0], s[1] * k[1]);
    c = frac(c[0] * k[0], c[1] * k[1]);
    if (t === "T") c = frac(c[0] + c[1], c[1]);
  }
  return [s, c];
};
/** The same with ordinary numbers: the two ends of the image of 0 <= x < p, where p = 1/(1 - m). The left end belongs to it, the right end does not. */
export const bar = (word, l, m) => {
  let s = 1, c = 0;
  for (const t of [...word].reverse()) t === "D" ? ((s *= l), (c *= l)) : ((s *= m), (c = c * m + 1));
  const p = 1 / (1 - m);
  return [c, c + s * p];
};
export const words = (n, two = "DT") => (n ? words(n - 1, two).flatMap((w) => [...two].map((s) => w + s)) : [""]);
export const late = ["D" + "T".repeat(10) + "DDTDDT" + "D".repeat(10), "TTDDDDDDTTDDTDTDTDDTTDDTDTT"];

// ---- Steps of two, with undoing: the way home
/** The steps that lead from the pair to one that no step makes smaller. */
export const home = ([x, y]) => {
  const way = [[x, y]];
  let w = "";
  while (Math.abs(x) !== Math.abs(y) && x && y) {
    const s = Math.abs(x) > Math.abs(y) ? (x * y > 0 ? "A" : "a") : x * y > 0 ? "B" : "b";
    [x, y] = step(s, [x, y], 2);
    way.push([x, y]), (w += s);
  }
  return { way, word: w, end: [x, y] };
};
export const homeSays = (p) => {
  const [x, y] = home(p).end, d = gcd(...p), n = home(p).word.length, way = n ? `${n} ${n === 1 ? "step back leads" : "steps back lead"} to (${x}, ${y})` : `(${x}, ${y}) is a home itself`;
  return `${way}.${x && y ? " This home belongs to a ring of four points." : d > 1 ? " Both numbers were multiples of " + d + ", and this has not changed." : ""}`;
};

// ---- Motions of the plane and other maps z -> pz + q with complex numbers
const cm = ([a, b], [c, d]) => [a * c - b * d, a * d + b * c];
const ca = ([a, b], [c, d]) => [a + c, b + d];
export const after = ([p, q], [r, s]) => [cm(p, r), ca(cm(p, s), q)];
export const back = ([[a, b], q]) => { const n = a * a + b * b, i = [a / n, -b / n]; return [i, cm(i, q).map((v) => -v)]; };
export const put = ([p, q], z) => ca(cm(p, z), q);
export const turnAbout = (angle, size, c) => { const p = [size * Math.cos(angle), size * Math.sin(angle)]; return [p, ca(c, cm(p, c).map((v) => -v))]; };
/** x y X X Y x y x Y X X y x Y: a commutator, and the same commutator moved by x, do not mind the order. */
export const fool = "xyXXYxyxYXXyxY";
/** All places on the way, the first letter being done last. */
export const trail = (word, x, y) => {
  const by = { x, y, X: back(x), Y: back(y) };
  let g = [[1, 0], [0, 0]];
  return [g, ...[...word].reverse().map((s) => (g = after(by[s], g)))];
};
export const reduced = (w) => { const o = []; for (const s of w) { const l = o.at(-1); if (l && l !== s && l.toLowerCase() === s.toLowerCase()) o.pop(); else o.push(s); } return o.join(""); };

// ---- Small worlds: remainders on division by p, with steps of two
export const isPrime = (n) => { if (n < 2) return false; for (let d = 2; d * d <= n; d++) if (n % d === 0) return false; return true; };
const rest = (n, p) => ((n % p) + p) % p;
/** Where the place goes in the world of p. The letter on the right acts first. */
export const carry = (word, place, p) => [...word].reverse().reduce((q, s) => step(s, q, 2).map((v) => rest(v, p)), place.map((v) => rest(v, p)));
export const places = (p) => Array.from({ length: p * p }, (_, i) => [i % p, Math.floor(i / p)]);
export const fooled = (word, p) => [[1, 0], [0, 1]].every((q) => `${carry(word, q, p)}` === `${q}`);
export const opposite = (s, t) => s !== t && s.toLowerCase() === t.toLowerCase();
export const worlds = [3, 5, 7, 11];
export const smallSays = (word, p) => {
  if (!word) return "The empty word leaves every place where it is.";
  const n = places(p).filter((q) => `${carry(word, q, p)}` === `${q}`).length;
  return n === p * p ? `All ${n} places come back. The word fools the world with ${p}.` : `${n} of ${p * p} places ${n === 1 ? "comes" : "come"} back. The world with ${p} notices this word.`;
};
export const fooledSay = (word) => { const l = word ? worlds.filter((p) => fooled(word, p)) : []; return word ? (l.length ? `Of the worlds with 3, 5, 7 and 11 it fools: ${l.join(", ")}.` : "It fools none of the worlds with 3, 5, 7 and 11.") : ""; };

// ---- Rounds: add m y to x, then subtract m times the new x from y
export const round = ([x, y], m) => { const u = x + m * y; return [u, y - m * u]; };
export const kept = ([x, y], m) => x * x + y * y + m * x * y;
export const closing = (k, j = 1) => 2 * Math.sin((Math.PI * j) / k);
export const mul = ([a, b, c, d], [e, f, g, h]) => [a * e + b * g, a * f + b * h, c * e + d * g, c * f + d * h];
export const shears = (m) => ({ a: [1, m, 0, 1], A: [1, -m, 0, 1], b: [1, 0, m, 1], B: [1, 0, -m, 1] });
export const matrix = (word, m) => [...word].reduce((M, s) => mul(M, shears(m)[s]), [1, 0, 0, 1]);
/** Where one stands after each half round. */
export const walk = (m, rounds, start = [0, 1]) => { const l = [start]; let p = start; for (let i = 0; i < rounds; i++) { const u = [p[0] + m * p[1], p[1]]; p = [u[0], u[1] - m * u[0]]; l.push(u, p); } return l; };
/** The first of the rounds 1 to `most` after which the pair (0, 1) is less than 0.02 away from its place, and how far it is away then. Null if it is none of these. */
export const nearest = (m, most = 40) => {
  const l = walk(m, most).filter((_, i) => i && i % 2 === 0), far = l.map(([x, y]) => Math.hypot(x, y - 1));
  const k = far.findIndex((d) => d < 0.02);
  return k < 0 ? null : { rounds: k + 1, far: far[k] };
};
export const roundsSays = (m) => {
  if (m >= 2) return "The points run away and do not come back.";
  const n = nearest(m);
  if (!n) return "The points stay on an ellipse. After none of the first 40 rounds is the point closer than 0.02 to the beginning.";
  return n.far < 1e-9 ? `After ${n.rounds} rounds the point is back where it began, as far as the computer can calculate.` : `After ${n.rounds} rounds the point is almost back. It is ${n.far < 5e-5 ? "less than 0.0001 away" : `less than 0.02 away, about ${n.far.toFixed(5)}`}.`;
};
/** The next setting of the slider (0.1, 0.1005, 0.101, ..., 2.3) above m for d = 1, or below m for d = -1. If there is none, the end of the slider.
    m is a setting of the slider or the value √2 − 1 of the button: a value within 5e-10 of a setting counts as this setting. */
export const nudge = (m, d) => {
  const q = (m - 0.1) / 0.0005, on = Math.abs(q - Math.round(q)) < 1e-6, k = on ? Math.round(q) + d : d > 0 ? Math.ceil(q) : Math.floor(q);
  return +(0.1 + 0.0005 * Math.max(0, Math.min(4400, k))).toFixed(4);
};
// ---- what the other pieces say
export const lists = [["a", "aaba", "baab"], ["ab", "abb"], ["aba", "bab", "abab"], ["a", "ab", "bb"]];
/** Whether one of the bricks of the list can be the first one of the empty row, beside a row that is not empty. */
export const canBegin = (row, list) => list.some((b) => b !== row[0] && over(row.join(""), b) !== null);
/** `list` holds the bricks that there are. Without it, nothing is said about whether one of them fits. */
export const bricksSay = (top, low, list) => {
  if (!top.length && !low.length) return "Lay a brick above and a different one below.";
  const s = top.join(""), t = low.join(""), o = over(s, t);
  if ((!s || !t) && list && !canBegin(s ? top : low, list)) return "No other brick fits at the beginning of the empty row. Take a brick back or begin again.";
  if (!s || !t) return `Now lay another brick ${s ? "below" : "above"}.`;
  return o === "" ? `Both rows are ${s}. It can be read in two ways.` : `${o} sticks out ${s.length > t.length ? "above" : "below"}.`;
};
const gold = (Math.sqrt(5) - 1) / 2;
/** The pairs of machines: exact fractions where there are some, and the numbers. */
export const kinds = {
  half: { l: 1 / 2, m: 1 / 2, exact: [[1n, 2n], [1n, 2n]] },
  thirds: { l: 2 / 3, m: 2 / 3, exact: [[2n, 3n], [2n, 3n]] },
  gold: { l: gold, m: gold },
  late: { l: 2 / 3, m: 3 / 5, exact: [[2n, 3n], [3n, 5n]] },
};
const slope = (w, k) => [...w].reduce((s, t) => s * (t === "D" ? k.l : k.m), 1);
/** The same map or not: exactly for fractions, and up to the last digits of the computer for the others. */
export const sameMap = (u, v, k) => {
  if (k.exact) { const [p, q] = [u, v].map((w) => machine(w, ...k.exact).flat().join()); return p === q; }
  return Math.abs(slope(u, k) - slope(v, k)) < 1e-12 && Math.abs(bar(u, k.l, k.m)[0] - bar(v, k.l, k.m)[0]) < 1e-12;
};
export const machinesSay = (u, v, k) => (u === v ? (u ? "Both histories are the same so far." : "Write two different histories.") : sameMap(u, v, k) ? "Two different histories, and the same map!" : "The two maps are different.");
export const trackSays = (n) => (n === 0 ? "The sheet lies at the beginning." : n === fool.length ? "All fourteen motions are done. The sheet is back." : `${n} of 14 motions are done.`);
