// The mathematics behind the pieces. Nothing here knows about the page. A row is a word in L and R, from the ground upwards.
export const range = (n) => [...Array(n).keys()];
export const mirror = (w) => w.replace(/./g, (c) => (c === "L" ? "R" : "L"));
/** What each stick counts, with its sign. */
export function counts(w) {
  let s = 1, changed = false;
  return [...w].map((c, i) => {
    if (i && (changed || c !== w[i - 1])) (changed = true), (s /= 2);
    return c === "L" ? s : -s;
  });
}
export const value = (w) => counts(w).reduce((a, b) => a + b, 0);
export const total = (rows) => rows.reduce((a, w) => a + value(w), 0);
/** All moves of a player: [row, height]. */
export const moves = (rows, who) => rows.flatMap((w, i) => [...w].flatMap((c, j) => (c === who ? [[i, j]] : [])));
export const pull = (rows, [i, j]) => rows.map((w, k) => (k === i ? w.slice(0, j) : w));
/** The best move: the one that costs least. */
export const best = (rows, who) => {
  const sign = who === "L" ? 1 : -1;
  return moves(rows, who).map((m) => [sign * total(pull(rows, m)), m]).sort((a, b) => b[0] - a[0])[0]?.[1];
};
export const starts = { a: ["LR", "LR", "R"], b: ["LRR", "LR", "RL", "LR"], c: ["LLR", "RRL", "LRR"], d: ["LRL", "RL", "RLL"], e: ["LRL", "RL", "RLL", "LRRR", "R"] };

/** The row of a number, at most `most` sticks. */
export function row(x, most = 60) {
  let w = "", at = 0, s = 1, passed = false;
  while (w.length < most && at !== x) {
    const c = x > at ? "L" : "R";
    if (w && (passed || c !== w[w.length - 1])) (passed = true), (s /= 2);
    w += c;
    at += c === "L" ? s : -s;
  }
  return w;
}
/** The simplest number strictly between a and b. */
export function simplest(a, b) {
  let w = "";
  for (let v = 0; w.length < 80; v = value(w)) {
    if (v <= a) w += "L";
    else if (v >= b) w += "R";
    else return v;
  }
}
/** A number with a power of two below, as LaTeX. */
export function tex(v) {
  let q = 1, a = Math.abs(v);
  while (a % 1) (a *= 2), (q *= 2);
  return `${v < 0 ? "-" : ""}${q === 1 ? a : `\\frac{${a}}{${q}}`}`;
}
export const riddles = [["LRL", "R"], ["LLR", "RL", "RLL"], ["LRR", "LRR", "LRL"], ["RRL", "LRRL", "LRL"]];

// ---- dominoes ---- a board is a string of 0 (free) and 1, with w columns
export const place = (b, w, who, i) => {
  const j = who === "L" ? i + w : i + 1;
  if (b[i] !== "0" || j >= b.length || b[j] !== "0" || (who === "R" && j % w === 0)) return null;
  return [...b].map((c, k) => (k === i || k === j ? "1" : c)).join("");
};
const memo = new Map();
/** Does the one who moves now win? */
export function wins(b, w, who) {
  const key = b + w + who;
  if (!memo.has(key)) memo.set(key, range(b.length).some((i) => { const n = place(b, w, who, i); return n !== null && !wins(n, w, who === "L" ? "R" : "L"); }));
  return memo.get(key);
}
