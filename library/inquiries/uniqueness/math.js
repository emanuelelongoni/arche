// What the pieces of "Two hands, one form" calculate. A form is a letter (a string) or [name, ...forms].
export const isLetter = (t) => typeof t === "string";
export const print = (t) => (isLetter(t) ? t : t.length === 1 ? t[0] : `${t[0]}(${t.slice(1).map(print).join(", ")})`);
export const put = (t, x, by) => (isLetter(t) ? (t === x ? by : t) : [t[0], ...t.slice(1).map((u) => put(u, x, by))]);
export const occurs = (x, t) => (isLetter(t) ? t === x : t.slice(1).some((u) => occurs(x, u)));
export const same = (a, b) => print(a) === print(b);
const first = (a, b) => {
  if (isLetter(a) || isLetter(b)) return same(a, b) ? null : [a, b];
  if (a[0] !== b[0] || a.length !== b.length) return [a, b];
  for (let i = 1; i < a.length; i++) { const d = first(a[i], b[i]); if (d) return d; }
  return null;
};
/** One step: where the forms differ first, and what follows. */
export function step(a, b) {
  const d = first(a, b);
  if (!d) return { end: "fits" };
  let [s, t] = d;
  if (!isLetter(s) && !isLetter(t)) return { end: "clash", s, t };
  if (!isLetter(s)) [s, t] = [t, s];
  if (occurs(s, t)) return { end: "inside", s, t };
  return { s, t, a: put(a, s, t), b: put(b, s, t) };
}
export const solve = (a, b) => { for (;;) { const r = step(a, b); if (r.end) return r.end === "fits" ? a : null; [a, b] = [r.a, r.b]; } };
export const common = (a, b, names = new Map()) => {
  if (!isLetter(a) && !isLetter(b) && a[0] === b[0] && a.length === b.length) return [a[0], ...a.slice(1).map((u, i) => common(u, b[i + 1], names))];
  const k = `${print(a)}|${print(b)}`;
  if (!names.has(k)) names.set(k, `v${names.size}`);
  return names.get(k);
};
const H = ["harbour"], C = ["castle"], trip = (a, b) => ["trip", a, b], back = (a) => ["back", a], pair = (a) => ["pair", a, a];
export const PAIRS = [
  { name: "Ada and Ben", a: trip("x", back("x")), b: trip(["via", H, "y"], "z") },
  { name: "Second pair", a: trip("x", "x"), b: trip("y", back("y")) },
  { name: "Third pair", a: trip("x", back(C)), b: trip(H, back("x")) },
  { name: "Fourth pair", a: ["row", "x", "y", "z"], b: ["row", pair("u"), pair("x"), pair("y")] },
];
export const formSays = (r) =>
  !r ? "The first place where they differ comes next." : r.end === "fits" ? "Both are the same now. This is the most open common form."
  : r.end === "clash" ? `Here ${print(r.s)} stands on ${print(r.t)}. There is no common filling.`
  : r.end === "inside" ? `${print(r.s)} would have to be ${print(r.t)} and would contain itself. There is no common filling.` : `${print(r.s)} must be ${print(r.t)}. It is filled in everywhere.`;

export const TOWNS = ["Bern", "Rome", "Oslo"];
export const PEOPLE = ["Ada", "Ben", "Cleo", "Dan"], CLUBS = ["chess", "choir", "rowing", "football"];
export const join = (p, c) => p.flatMap((t, i) => c.flatMap((u, j) => (t === u ? [[i, j]] : [])));
export const joinSays = (p, c) => { const n = join(p, c).length; return `The joined list has ${n} ${n === 1 ? "row" : "rows"}.`; };

export const FUNCTIONS = [["x", (x) => x], ["x^2", (x) => x * x], ["a\\ wave", (x) => 0.5 + 0.45 * Math.sin(7 * x)]];
/** The pieces after n steps: place, width, weight, smallest and largest value (sampled, both ends included). */
export const cut = (f, p, n) => Array.from({ length: 2 ** n }, (_, k) => {
  const w = 2 ** -n, v = Array.from({ length: 65 }, (_, i) => f((k + i / 64) * w));
  let weight = 1;
  for (let j = 0; j < n; j++) weight *= (k >> j) & 1 ? p : 1 - p;
  return { x: k * w, w, weight, low: Math.min(...v), high: Math.max(...v) };
});
export const bounds = (c) => [c.reduce((s, q) => s + q.weight * q.low, 0), c.reduce((s, q) => s + q.weight * q.high, 0)];
export const weightSays = (c) => { const [l, u] = bounds(c); return `The average lies between about ${l.toFixed(3)} and ${u.toFixed(3)}.`; };

export const crease = (k) => { while (k % 2 === 0) k /= 2; return k % 4 === 1 ? "D" : "U"; };
/** Folding really: the layers from below, each a part of the strip with its side up. */
export function fold(n) {
  let layers = [[0, 1]], marks = {};
  for (let i = 1; i <= n; i++) {
    const half = 2 ** -i;
    for (const [at, up] of layers) marks[at + half] = up > 0 ? "D" : "U";
    const right = layers.map(([at, up]) => (up > 0 ? [at + half, -1] : [at, 1]));
    const left = layers.map(([at, up]) => (up > 0 ? [at, 1] : [at + half, -1]));
    layers = [...left, ...right.reverse()];
  }
  return Object.keys(marks).map(Number).sort((a, b) => a - b).map((k) => marks[k]).join("");
}
/** The corners of the strip after n folds, each crease opened to the angle a (180 is flat). */
export const strip = (n, a) => {
  const P = [[0, 0]]; let d = 0, x = 0, y = 0;
  for (let k = 1; k <= 2 ** n; k++) {
    x += Math.cos(d); y += Math.sin(d); P.push([x, y]);
    if (k < 2 ** n) d += ((crease(k) === "D" ? -1 : 1) * (180 - a) * Math.PI) / 180;
  }
  return P;
};
export const stripSays = (n, a) => `${n} ${n === 1 ? "fold" : "folds"}, ${2 ** n - 1} ${n === 1 ? "crease" : "creases"}${n < 5 ? `: ${Array.from({ length: 2 ** n - 1 }, (_, i) => crease(i + 1)).join(" ")}` : ""}.${a === 180 ? " The strip lies flat." : ""}`;

export const digits = (a, b) => { if (a === b) return false; const [s, l] = a < b ? [a, b] : [b, a]; return s < 31 && ((l >> s) & 1) === 1; };
/** A network tossed by a fixed mixture of digits, so that it is the same at each visit. */
export const tossed = (seed) => (a, b) => {
  if (a === b) return false;
  const [s, l] = a < b ? [a, b] : [b, a];
  let h = (Math.imul(s + 1, 0x9e3779b1) ^ Math.imul(l + 1, 0x85ebca6b) ^ Math.imul(seed + 1, 0xc2b2ae35)) >>> 0;
  h = Math.imul(h ^ (h >>> 15), 0x2c1b3c6d); h = Math.imul(h ^ (h >>> 12), 0x297a2d39); h ^= h >>> 15;
  return (h & 1) === 1;
};
/** The next pair: the first free point on one side and the first partner for it on the other. */
export function partner(from, to, pairs, side) {
  const mine = pairs.map((p) => p[side]), yours = pairs.map((p) => p[1 - side]);
  let g = 0; while (mine.includes(g)) g++;
  let h = 0; while (yours.includes(h) || mine.some((m, i) => from(m, g) !== to(yours[i], h))) h++;
  return side ? [h, g] : [g, h];
}
export const twinSays = (pairs, last) => !pairs.length ? "No point has a partner yet." : `${last[1] ? "On the right" : "On the left"} point ${last[0][last[1]]} was next. Its partner is ${last[0][1 - last[1]]}. ${pairs.length} ${pairs.length === 1 ? "pair fits" : "pairs fit"}.`;
