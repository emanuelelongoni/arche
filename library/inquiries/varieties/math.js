// The mathematics of the pieces, without a page.
export const range = (n) => Array.from({ length: n }, (_, i) => i);
export const names = "abcdefgh";
/** Kinds of cards: how many lamps, which rows please the card, and what stands on it. */
export const kinds = {
  on: { n: 1, like: ([x]) => x === 1, words: ([a]) => `$${a}$ burns` },
  off: { n: 1, like: ([x]) => x === 0, words: ([a]) => `$${a}$ is off` },
  or: { n: 2, like: ([x, y]) => x + y > 0, words: ([a, b]) => `$${a}$ or $${b}$ burns` },
  nand: { n: 2, like: ([x, y]) => x + y < 2, words: ([a, b]) => `$${a}$ or $${b}$ is off` },
  dif: { n: 2, like: ([x, y]) => x !== y, words: ([a, b]) => `$${a}$ and $${b}$ differ` },
  imp: { n: 2, like: ([x, y]) => x <= y, words: ([a, b]) => `if $${a}$ burns, then $${b}$` },
  and: { n: 3, like: ([x, y, z]) => x * y <= z, words: ([a, b, c]) => `if $${a}$ and $${b}$ burn, then $${c}$` },
  or3: { n: 3, like: ([x, y, z]) => x + y + z > 0, words: ([a, b, c]) => `$${a}$, $${b}$ or $${c}$ burns` },
  even: { n: 3, like: ([x, y, z]) => (x + y + z) % 2 === 0, words: ([a, b, c]) => `of $${a}$, $${b}$, $${c}$ an even number burn` },
  odd: { n: 3, like: ([x, y, z]) => (x + y + z) % 2 === 1, words: ([a, b, c]) => `of $${a}$, $${b}$, $${c}$ an odd number burn` },
  one: { n: 3, like: ([x, y, z]) => x + y + z === 1, words: ([a, b, c]) => `of $${a}$, $${b}$, $${c}$ exactly one burns` },
  nae: { n: 3, like: ([x, y, z]) => (x + y + z) % 3 > 0, words: ([a, b, c]) => `$${a}$, $${b}$, $${c}$ are not all alike` },
};
export const words = ([kind, ...l]) => kinds[kind].words(l.map((i) => names[i]));
export const content = ([kind, ...l], row) => kinds[kind].like(l.map((i) => row[i]));
export const bits = (n, x) => range(n).map((i) => (x >> (n - 1 - i)) & 1);
export const allRows = (n) => range(2 ** n).map((x) => bits(n, x));
export const solutions = (cards, n) => allRows(n).filter((r) => cards.every((c) => content(c, r)));
export const row = (s) => [...s].map(Number);
const shuffle = (l, any) => {
  for (let i = l.length - 1; i > 0; i--) {
    const j = any(i + 1), x = l[i];
    l[i] = l[j];
    l[j] = x;
  }
  return l;
};

// ---- Mixing three rows.
/** A rule that looks only at how many of the lamps burn: burn[k] says whether k burning lamps make a burning one. */
export const count = (burn, rows) => rows[0].map((_, i) => burn[rows.reduce((s, r) => s + r[i], 0)]);
export const boxes = [
  { name: "First pile", cards: [["or", 0, 1], ["nand", 0, 2], ["or", 2, 3], ["dif", 3, 4], ["imp", 1, 5], ["nand", 4, 5]], show: ["010101", "011101", "100100"], good: "0011" },
  { name: "Second pile", cards: [["even", 0, 1, 2], ["odd", 1, 3, 4], ["even", 2, 4, 5], ["odd", 0, 3, 5]], show: ["000011", "000100", "011001"], good: "0101" },
  { name: "Third pile", cards: [["on", 3], ["and", 0, 1, 2], ["and", 2, 3, 4], ["and", 1, 4, 5], ["nand", 0, 5]], show: ["010100", "010111", "100110"], good: "0001" },
  { name: "Fourth pile", cards: [["one", 0, 1, 2], ["one", 2, 3, 4], ["one", 0, 4, 5]], show: ["001001", "010010", "010101"], good: "" },
];
/** Three different solutions of a pile, chosen by chance. */
export const three = (cards, n, any) => shuffle(solutions(cards, n), any).slice(0, 3);

// ---- What must burn. A card is [lamps, lamp] for "if ... then", or [lamps] for "do not all burn".
export const list = (l) => (l.length === 1 ? `$${names[l[0]]}$` : `${l.slice(0, -1).map((i) => `$${names[i]}$`).join(", ")} and $${names[l.at(-1)]}$`);
export const cardWords = ([a, b]) => (b === undefined ? `${list(a)} do not ${a.length === 2 ? "both" : "all"} burn` : a.length ? `if ${list(a)} burn${a.length === 1 ? "s" : ""}, then $${names[b]}$` : `$${names[b]}$ burns`);
export const happy = ([a, b], on) => !a.every((i) => on[i]) || (b !== undefined && !!on[b]);
/** Switch on what must burn, beginning with the lamps of `from`. Gives null if there is no solution above them. */
export const darkest = (cards, n, from = Array(n).fill(0)) => {
  const on = [...from];
  for (;;) {
    const c = cards.find((x) => !happy(x, on));
    if (!c) return on;
    if (c[1] === undefined) return null;
    on[c[1]] = 1;
  }
};
const sum = (l) => l.reduce((s, x) => s + x, 0);
/** A pile for n lamps whose darkest solution has between 4 and n - 2 lamps. */
export const conclude = (n, any) => {
  for (;;) {
    const first = any(n), cards = [[[], first]];
    for (let k = 0; k < 7; k++) {
      const a = [...new Set([any(n), any(n)])].sort(), b = any(n);
      if (!a.includes(b) && b !== first) cards.push([a, b]);
    }
    if (new Set(cards.map(String)).size < cards.length) continue;
    const low = darkest(cards, n), m = sum(low), off = range(n).filter((i) => !low[i]);
    if (m < 4 || m > n - 2) continue;
    cards.push([[off[0], first].sort()]);
    return shuffle(cards, any);
  }
};
export const forceWords = (cards, on) => {
  const m = sum(on), bad = cards.filter((c) => !happy(c, on)).length, burn = m === 1 ? "One lamp burns" : `${m || "No"} lamps burn`;
  if (bad) return `${burn}, and ${bad === 1 ? "one card is" : `${bad} cards are`} not content.${darkest(cards, on.length, on) ? "" : " Now switching on more lamps will not help any longer. Begin again."}`;
  const low = sum(darkest(cards, on.length));
  return m === low ? `All cards are content, with $${m}$ lamps. Each of them had to burn.` : `All cards are content, with $${m}$ lamps. But $${low}$ would have been enough.`;
};

// ---- Hours. d[i][j] is the bound in t_j - t_i <= d[i][j].
export const people = ["Ada", "Ben", "Cleo", "Dan", "Eve"];
export const hours = range(13).map((i) => i + 8);
/** A wish [i, j, lo, hi]: person j between lo and hi hours after person i. The bounds 12 and -12 say nothing. */
export const days = [
  [[0, 1, 2, 12], [1, 2, 2, 5], [2, 3, 1, 12], [0, 3, -12, 9], [3, 4, 2, 12], [1, 4, -12, 8]],
  [[1, 0, 3, 12], [0, 3, 1, 4], [3, 2, 3, 12], [1, 4, 4, 6], [4, 2, -12, 5], [1, 2, -12, 11]],
  [[4, 2, 2, 4], [2, 0, 2, 12], [0, 1, 1, 3], [1, 3, 2, 12], [4, 3, -12, 10], [4, 1, -12, 8]],
];
export const bounds = (wishes) => {
  const d = people.map((_, i) => people.map((_, j) => (i === j ? 0 : 12)));
  for (const [i, j, lo, hi] of wishes) {
    d[i][j] = Math.min(d[i][j], hi);
    d[j][i] = Math.min(d[j][i], -lo);
  }
  return d;
};
/** All conclusions about two people at a time. A sixth quantity stands at 8 o'clock and holds the edges of the day. */
export const shortest = (d0) => {
  const n = d0.length, d = [...d0.map((r) => [...r, 0]), [...Array(n).fill(12), 0]];
  for (const k of range(n + 1)) for (const i of range(n + 1)) for (const j of range(n + 1)) d[i][j] = Math.min(d[i][j], d[i][k] + d[k][j]);
  return d;
};
/** May person j have the hour v, if one looks only at those who have one already? */
export const allowed = (d, t, j, v) => {
  const n = people.length;
  if (d.length > n && (v - 8 > d[n][j] || 8 - v > d[j][n])) return false;
  return t.every((u, i) => u === null || i === j || (v - u <= d[i][j] && u - v <= d[j][i]));
};
export const wishWords = ([i, j, lo, hi]) => {
  const a = people[i], b = people[j], h = (x) => `$${x}$ hour${x === 1 ? "" : "s"}`;
  if (hi >= 12) return `${b} at least ${h(lo)} after ${a}`;
  if (lo <= -12) return `${b} at most ${h(hi)} after ${a}`;
  return `${b} between $${lo}$ and ${h(hi)} after ${a}`;
};
export const dayWords = (d, t) => {
  if (t.every((x) => x !== null)) return "Everybody has an hour, and all wishes are fulfilled.";
  const stuck = people.filter((_, j) => t[j] === null && !hours.some((v) => allowed(d, t, j, v)));
  if (stuck.length) return `No hour is left for ${stuck.join(" and ")}. Something has to be taken back.`;
  return t.some((x) => x !== null) ? "For everybody who has no hour yet, some hour is still white." : "Choose a white hour for somebody.";
};

// ---- Odd sums. Rows are numbers, and x ^ y ^ z is the rule.
export const spread = (l) => {
  let m = [];
  for (const r of l) if (!m.length) m = [r]; else if (!m.includes(r)) m = [...m, ...m.map((x) => x ^ m[0] ^ r)];
  return m;
};
export const secret = (any) => {
  let l = [any(64)];
  while (l.length < 8) l = spread([...l, any(64)]);
  return l;
};

// ---- Rules with three places as rows of eight lamps: f[4x + 2y + z].
export const apply = (f, rows) => rows[0].map((_, i) => f[rows.reduce((s, r) => 2 * s + r[i], 0)]);
export const triples = (l) => l.flatMap((a) => l.flatMap((b) => l.map((c) => [a, b, c])));
export const pleased = (kind) => allRows(kinds[kind].n).filter(kinds[kind].like);
/** Three rows that please the card while the row that f makes of them does not, or undefined. */
export const broken = (f, kind) => triples(pleased(kind)).find((t) => !kinds[kind].like(apply(f, t)));
const memo = {};
export const keepers = (kind) => (memo[kind] ??= range(256).map((x) => !broken(bits(8, x), kind)));
export const howMany = (box) => range(256).filter((x) => box.every((k) => keepers(k)[x])).length;

// ---- The six good rules, written with three places.
export const good = [
  ["always off", [0, 0, 0, 0, 0, 0, 0, 0]],
  ["always on", [1, 1, 1, 1, 1, 1, 1, 1]],
  ["both", [0, 0, 0, 0, 0, 0, 1, 1]],
  ["either", [0, 0, 1, 1, 1, 1, 1, 1]],
  ["the vote", [0, 0, 0, 1, 0, 1, 1, 1]],
  ["$x + y + z$", [0, 1, 1, 0, 1, 0, 0, 1]],
];
export const swapRule = [1, 1, 1, 1, 0, 0, 0, 0];
export const keeps = (f, box) => box.every((k) => !broken(f, k));
export const verdict = (box) => {
  const left = good.filter(([, f]) => keeps(f, box)).length;
  if (!box.length) return "The box is empty. All six rules burn.";
  if (left) return `${left === 1 ? "One good rule is" : `$${left}$ good rules are`} left. For all puzzles from this box there is a fast method.`;
  return keeps(swapRule, box) ? "All six are out. What is left takes the value of a single place, or this value swapped." : "All six are out. What is left takes the value of a single place. So everything can be made from this box.";
};

// ---- An election. An order is a list of three candidates, the best one first.
export const cand = ["Ada", "Ben", "Cleo"];
export const answers = (o) => [[0, 1], [1, 2], [2, 0]].map(([a, b]) => +(o.indexOf(a) < o.indexOf(b)));
export const majority = (rows) => rows[0].map((_, i) => +(2 * sum(rows.map((r) => r[i])) > rows.length));
export const orders = [[0, 1, 2], [0, 2, 1], [1, 0, 2], [1, 2, 0], [2, 0, 1], [2, 1, 0]];
export const orderOf = (a) => orders.find((o) => answers(o).join() === a.join());
export const countryWords = (a) => {
  const o = orderOf(a);
  if (o) return `The country has the order ${o.map((i) => cand[i]).join(", ")}.`;
  return a[0] ? "Ada stands before Ben, Ben before Cleo, and Cleo before Ada. The country has no order." : "Ben stands before Ada, Ada before Cleo, and Cleo before Ben. The country has no order.";
};

// ---- Rock, paper, scissors are 0, 1, 2, and each is beaten by the next one.
export const win = (x, y) => ((x + 1) % 3 === y ? y : x);
export const mixRows = (a, b) => a.map((x, i) => win(x, b[i]));
const grow = (l) => {
  const seen = new Set(l.map(String)), out = [];
  l.forEach((a, i) => l.slice(0, i).forEach((b) => {
    const c = mixRows(a, b);
    if (!seen.has(String(c))) {
      seen.add(String(c));
      out.push(c);
    }
  }));
  return out;
};
/** Three rows and a wanted one that takes at least three new rows, and for which three are enough. */
export const wanted = (any) => {
  for (;;) {
    const l = range(3).map(() => range(4).map(() => any(3)));
    if (new Set(l.map(String)).size < 3) continue;
    const near = new Set(l.map(String)), far = new Map();
    for (const a of grow(l)) {
      near.add(String(a));
      for (const b of grow([...l, a])) {
        near.add(String(b));
        for (const c of grow([...l, a, b])) far.set(String(c), c);
      }
    }
    const goals = [...far].filter(([k]) => !near.has(k));
    if (goals.length) return { rows: l, goal: goals[any(goals.length)][1] };
  }
};
