// The mathematics of the pieces of "Nothing more than asked", without a page.

// Fire: cells of an n by n board are numbers, row * n + column.
export const around = (c, n) => {
  const x = c % n, y = (c - x) / n;
  return [[x - 1, y], [x + 1, y], [x, y - 1], [x, y + 1]].filter(([a, b]) => a >= 0 && b >= 0 && a < n && b < n).map(([a, b]) => b * n + a);
};
export const threatened = (fire, n) => Array.from({ length: n * n }, (_, c) => c).filter((c) => !fire.has(c) && around(c, n).filter((d) => fire.has(d)).length >= 2);
export const burnt = (start, n, pick = (list) => list[0]) => {
  const fire = new Set(start);
  for (let t; (t = threatened(fire, n)).length; ) fire.add(pick(t));
  return fire;
};
export const edge = (fire, n) => [...fire].reduce((s, c) => s + 4 - around(c, n).filter((d) => fire.has(d)).length, 0);

// Rules: [the lamps that are on, the lamps of which one must be on].
export const obeys = (set, rules) => rules.every(([a, b]) => !a.every((x) => set.includes(x)) || b.some((x) => set.includes(x)));
export const allowed = (lamps, rules) => {
  const out = [];
  for (let m = 0; m < 1 << lamps; m++) {
    const s = Array.from({ length: lamps }, (_, i) => i).filter((i) => (m >> i) & 1);
    if (obeys(s, rules)) out.push(s);
  }
  return out;
};
export const inside = (a, b) => a.every((x) => b.includes(x));
/** The allowed sets above `on` that contain no smaller one. */
export const minimal = (on, lamps, rules) => {
  const above = allowed(lamps, rules).filter((s) => inside(on, s));
  return above.filter((s) => !above.some((t) => t.length < s.length && inside(t, s)));
};

// Matchings. want[a] is the list of places in the order in which a likes them, rank the lists of the places.
export const start = (n) => ({ next: Array(n).fill(0), at: Array(n).fill(null), refused: [] });
export const free = (s) => s.next.map((_, a) => a).filter((a) => !s.at.includes(a));
export const ask = (s, a, want, rank) => {
  const b = want[a][s.next[a]], old = s.at[b], next = [...s.next], at = [...s.at];
  next[a]++;
  const keeps = old === null || rank[b].indexOf(a) < rank[b].indexOf(old) ? a : old, goes = keeps === a ? old : a;
  at[b] = keeps;
  return { next, at, refused: goes === null ? s.refused : [...s.refused, [goes, b]], last: { a, b, old, keeps } };
};
export const settle = (want, rank, pick = (list) => list[0]) => {
  let s = start(want.length);
  for (let f; (f = free(s)).length; ) s = ask(s, pick(f), want, rank);
  return s;
};
/** A matching is a list: the place of each applicant. */
export const blocks = (m, want, rank) => {
  const out = [];
  m.forEach((b, a) => want[a].slice(0, want[a].indexOf(b)).forEach((c) => rank[c].indexOf(a) < rank[c].indexOf(m.indexOf(c)) && out.push([a, c])));
  return out;
};
export const orders = (n) => (n ? orders(n - 1).flatMap((p) => Array.from({ length: n }, (_, i) => [...p.slice(0, i), n - 1, ...p.slice(i)])) : [[]]);
export const stable = (want, rank) => orders(want.length).filter((m) => !blocks(m, want, rank).length);
export const placeOf = (s) => s.at.map((_, a) => s.at.indexOf(a));
export const wants = [[3, 1, 0, 2], [0, 3, 1, 2], [0, 1, 3, 2], [3, 1, 2, 0]];
export const ranks = [[3, 0, 2, 1], [3, 2, 0, 1], [2, 3, 0, 1], [2, 3, 1, 0]];

// Walks: a list of arrows on places 0, 1, ..., and the start is 0.
export const walk = (step, k) => {
  const out = [0];
  while (out.length < k) out.push(step[out.at(-1)]);
  return out;
};
export const shape = (step) => {
  const seen = new Map();
  let p = 0, i = 0;
  while (!seen.has(p)) seen.set(p, i++), (p = step[p]);
  return { tail: seen.get(p), round: i - seen.get(p), missed: step.length - seen.size };
};

// The world with a letter i whose square is -1, sent to a clock.
export const roots = (n) => Array.from({ length: n }, (_, r) => r).filter((r) => (r * r + 1) % n === 0);
export const mod = (a, n) => ((a % n) + n) % n;

// Peg solitaire on the board of 33 holes, [x, y] with |x| <= 1 or |y| <= 1.
export const holes = Array.from({ length: 49 }, (_, i) => [(i % 7) - 3, 3 - Math.floor(i / 7)]).filter(([x, y]) => Math.abs(x) <= 1 || Math.abs(y) <= 1);
export const hole = (x, y) => holes.findIndex(([a, b]) => a === x && b === y);
export const jumps = holes.flatMap(([x, y], i) => [[1, 0], [-1, 0], [0, 1], [0, -1]].map(([dx, dy]) => [i, hole(x + dx, y + dy), hole(x + 2 * dx, y + 2 * dy)])).filter(([, b, c]) => b >= 0 && c >= 0);
/** The two colours of a hole: 1, 2 or 3 for each diagonal direction. In both the sum is taken without carrying. */
export const colours = ([x, y]) => [mod(x + y, 3) + 1, mod(x - y, 3) + 1];
export const watch = (pegs) => pegs.reduce(([a, b], i) => { const [c, d] = colours(holes[i]); return [a ^ c, b ^ d]; }, [0, 0]);

// Homophones.
export const pairs = ["bye by", "lead led", "maid made", "sow sew", "buy by", "sow so", "lye lie", "hour our", "knight night", "damn dam", "psalter salter", "plumb plum", "bass base", "butt but", "tolled told", "barred bard", "dammed damned", "chased chaste", "sign sine", "daze days", "cite sight", "jeans genes", "queue cue", "tax tacks", "phase faze", "chivvy chivy"].map((p) => p.split(" "));
/** What a pair still says when the letters in `gone` count for nothing: both sides, with equal ends taken off. */
export const says = ([a, b], gone) => {
  let p = [...a].filter((c) => !gone.has(c)), q = [...b].filter((c) => !gone.has(c));
  while (p.length && q.length && p[0] === q[0]) (p = p.slice(1)), (q = q.slice(1));
  while (p.length && q.length && p.at(-1) === q.at(-1)) (p = p.slice(0, -1)), (q = q.slice(0, -1));
  return [p.join(""), q.join("")];
};

// Sand: neighbours of each heap, grains, and the choice who gives way.
export const calmDown = (near, grains, pick = (l) => l[0], most = 10000) => {
  const g = [...grains], count = g.map(() => 0);
  for (let t = 0; t < most; t++) {
    const hot = g.map((_, i) => i).filter((i) => g[i] >= near[i].length);
    if (!hot.length) return { grains: g, count };
    const i = pick(hot);
    g[i] -= near[i].length;
    near[i].forEach((j) => g[j]++);
    count[i]++;
  }
  return null;
};
// The rules of the piece with six lamps, the lamps counted from 0.
export const ifthen = [[[0, 1], [2]], [[2, 4], [5]], [[3], [4]], [[5], [0]]];
export const ifor = [[[0, 1], [2, 3]], ...ifthen.slice(1)];
/** One way to end with a peg in the middle: from which hole to which. */
export const solution = [[4, 16], [7, 9], [0, 8], [2, 0], [9, 7], [6, 8], [10, 2], [12, 10], [15, 3], [0, 8], [13, 15], [15, 3], [17, 15], [19, 17], [17, 5], [2, 10], [22, 8], [3, 15], [20, 22], [23, 21], [29, 17], [26, 24], [30, 22], [15, 27], [32, 30], [30, 22], [21, 23], [23, 25], [10, 24], [25, 23], [28, 16]];
export const move = (pegs, from, to) => {
  const j = jumps.find(([a, , c]) => a === from && c === to);
  return j && pegs.includes(from) && pegs.includes(j[1]) && !pegs.includes(to) ? [...pegs.filter((i) => i !== from && i !== j[1]), to] : null;
};
