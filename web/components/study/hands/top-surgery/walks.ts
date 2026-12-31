/** Closed walks on a sheet with two holes, the words they spell, and which laws leave only the trivial group. */

export type P = [number, number];

export const [WIDE, HIGH, RIM] = [520, 340, 26];
export const HOLES: P[] = [
  [170, 160],
  [350, 160],
];
const LETTERS = ["a", "b"];

/** A letter is 1 or 2, its inverse −1 or −2. */
export type Word = number[];

const side = (p: P, q: P, r: P) => (q[0] - p[0]) * (r[1] - p[1]) - (q[1] - p[1]) * (r[0] - p[0]);

function distance(c: P, p: P, q: P) {
  const d: P = [q[0] - p[0], q[1] - p[1]];
  const len = d[0] ** 2 + d[1] ** 2;
  const t = len ? Math.min(1, Math.max(0, ((c[0] - p[0]) * d[0] + (c[1] - p[1]) * d[1]) / len)) : 0;
  return Math.hypot(p[0] + t * d[0] - c[0], p[1] + t * d[1] - c[1]);
}

export const edges = (walk: P[]) => walk.map((p, i) => [p, walk[(i + 1) % walk.length]] as [P, P]);

/** Does the walk run through a hole? */
export const blocked = (walk: P[]) => edges(walk).some(([p, q]) => HOLES.some((c) => distance(c, p, q) < RIM));

/** The crossings with the threads that lead from the holes upwards. From left to right counts as the letter, from right to left as its inverse. */
export function spell(walk: P[]): Word {
  return edges(walk).flatMap(([p, q]) =>
    HOLES.flatMap(([x, y], h) => {
      if (p[0] < x === q[0] < x) return [];
      const t = (x - p[0]) / (q[0] - p[0]);
      return p[1] + t * (q[1] - p[1]) < y ? [{ t, letter: p[0] < x ? h + 1 : -h - 1 }] : [];
    })
      .sort((u, v) => u.t - v.t)
      .map((u) => u.letter),
  );
}

export function reduce(word: Word): Word {
  const out: Word = [];
  for (const l of word) if (out[out.length - 1] === -l) out.pop();
  else out.push(l);
  return out;
}

/** Reduced also around the corner from the end to the beginning. */
export function around(word: Word): Word {
  let w = reduce(word);
  while (w.length > 1 && w[0] === -w[w.length - 1]) w = w.slice(1, -1);
  return w;
}

/** Points in which the walk meets itself, with the later of the two edges, which goes over the bridge. */
export function crossings(walk: P[]) {
  const e = edges(walk);
  const out: { at: P; over: number }[] = [];
  for (let i = 0; i < e.length; i++)
    for (let j = i + 2; j < e.length; j++) {
      if ((j + 1) % e.length === i) continue;
      const [[p, q], [r, s]] = [e[i], e[j]];
      const [u, v] = [side(p, q, r), side(p, q, s)];
      if (u * v >= 0 || side(r, s, p) * side(r, s, q) >= 0) continue;
      const t = u / (u - v);
      out.push({ at: [r[0] + t * (s[0] - r[0]), r[1] + t * (s[1] - r[1])], over: j });
    }
  return out;
}

/** The word in letters, with powers put together. Letters stand between underscores and exponents in ^{ }, for the component Say. */
export function letters(word: Word) {
  let out = "";
  for (let i = 0; i < word.length; ) {
    let k = i;
    while (word[k] === word[i]) k++;
    const power = Math.sign(word[i]) * (k - i);
    out += `_${LETTERS[Math.abs(word[i]) - 1]}_` + (power === 1 ? "" : `^{${power}}`.replace("-", "−"));
    i = k;
  }
  return out || "1";
}

/** What the law says in other words, if there is a short way to say it. */
export function meaning(word: Word) {
  const w = around(word);
  if (!w.length) return "The walk can be pulled together to a point without touching a hole. As a law it says nothing.";
  const kinds = new Set(w);
  if (kinds.size === 1) {
    const hole = Math.abs(w[0]) === 1 ? "left" : "right";
    if (w.length === 1) return `As a law it says that a walk around the ${hole} hole counts for nothing.`;
    return `As a law it says that ${w.length === 2 ? "two" : w.length === 3 ? "three" : w.length} rounds about the ${hole} hole count for nothing.`;
  }
  if (w.length === 4 && w[0] === -w[2] && w[1] === -w[3]) return "As a law it says that the order does not matter: _ab_ = _ba_.";
  if (w.length === 2) return w[0] * w[1] > 0 ? "As a law it says that each of the two letters is the inverse of the other." : "As a law it says that the two letters are equal: _a_ = _b_.";
  return `As a law it says ${letters(w)} = 1.`;
}

/** Once around a hole, over its thread: three corners. */
const round = (h: number, wide: number, top: number, low: number): P[] => [
  [HOLES[h][0] - wide, low],
  [HOLES[h][0] + (h ? 6 : -6), top],
  [HOLES[h][0] + wide, low],
];
const back = (w: P[]) => [...w].reverse();

/** Walks to begin with. The first corner is the beginning. */
export const WALKS: { name: string; walk: P[] }[] = [
  { name: "_ab_ = _ba_", walk: [[48, 244], [51, 63], [129, 70], [438, 22], [500, 154], [376, 256], [206, 96], [98, 134], [92, 317], [497, 300], [370, 68], [174, 280]] },
  { name: "_a_^{2} = 1", walk: [[20, 305], [120, 31], [303, 243], [94, 191], [191, 36], [373, 270]] },
  { name: "_a_ = 1", walk: round(0, 84, 44, 244) },
  { name: "_a_ = _b_", walk: [[56, 279], [80, 22], [431, 318], [479, 228], [373, 43], [172, 253]] },
];

export const move = (walk: P[], i: number, x: number, y: number) => walk.map((p, k) => (k === i ? ([x, y] as P) : p));

/* The trade. */

export type Law = "r" | "s" | "a" | "b" | "1";
export const SAYS: Record<Law, string> = { r: "_aba_^{−1} = _b_^{2}", s: "_bab_^{−1} = _a_^{2}", a: "_a_ = 1", b: "_b_ = 1", "1": "1 = 1" };
/** How the curves of the laws are drawn, small and without corners to pull. */
export const CURVES: Record<Law, P[]> = {
  r: [...round(0, 72, 62, 226), ...round(1, 70, 66, 222), ...back(round(0, 92, 40, 250)), ...back(round(1, 90, 46, 246)), ...back(round(1, 112, 22, 278))],
  s: [...round(1, 72, 62, 226), ...round(0, 70, 66, 222), ...back(round(1, 92, 40, 250)), ...back(round(0, 90, 46, 246)), ...back(round(0, 112, 22, 278))],
  a: round(0, 84, 44, 244),
  b: round(1, 84, 44, 244),
  "1": [[230, 290], [260, 236], [290, 290]],
};
/** What each of the four curves is before the trade, and after it. */
export const TRADES: [Law, Law][] = [
  ["r", "1"],
  ["s", "1"],
  ["1", "a"],
  ["1", "b"],
];
export const now = (done: boolean[]) => done.map((d, i) => TRADES[i][d ? 1 : 0]);

/** Do the laws leave only the trivial group? */
export const strict = (laws: Law[]) => [["r", "s"], ["a", "b"], ["r", "a"], ["s", "b"]].some((pair) => pair.every((l) => laws.includes(l as Law)));

/** Why the laws leave only the trivial group, or what they leave. */
export function why(laws: Law[]) {
  const has = (...l: Law[]) => l.every((x) => laws.includes(x));
  if (has("a", "b")) return "They contain _a_ = 1 and _b_ = 1, so only the trivial group is left.";
  if (has("r", "a")) return "With _a_ = 1 the first law becomes _b_ = _b_^{2}, so _b_ = 1. Only the trivial group is left.";
  if (has("s", "b")) return "With _b_ = 1 the second law becomes _a_ = _a_^{2}, so _a_ = 1. Only the trivial group is left.";
  if (has("r", "s")) return "The two tangled laws together leave only the trivial group.";
  const free = has("a") || has("s") ? "b" : "a";
  return `They leave more than the trivial group. No power _${free}_, _${free}_^{2}, _${free}_^{3} and so on becomes 1.`;
}

/** Tries to trade the curve number i. */
export function trade(done: boolean[], i: number) {
  const rest = now(done).filter((_, k) => k !== i);
  const allowed = strict(rest);
  return { rest, allowed, done: allowed ? done.map((d, k) => (k === i ? !d : d)) : done };
}
