// The mathematics of the pieces of "Taking turns", without a page.
export const range = (n) => Array.from({ length: n }, (_, i) => i);
const sum = (l) => l.reduce((x, y) => x + y, 0);

// ---- sharing: a turn is "a" or "b", turn i of n
export const prices = [
  { name: "$8, 7, \\dots, 1$", of: (i) => 8 - i },
  { name: "$64, 49, \\dots, 1$", of: (i) => (8 - i) ** 2 },
];
export const shares = (w, P) => ["a", "b"].map((x) => sum(range(w.length).filter((i) => w[i] === x).map(P)));
export const fair = (w) => prices.map((p) => shares(w, p.of)).map(([x, y]) => x === y);
export const saysShare = (w, k) => {
  const [x, y] = shares(w, prices[k].of), f = fair(w);
  const now = x === y ? "Both get the same." : `The ${x > y ? "first" : "second"} person is ahead by $${Math.abs(x - y)}$.`;
  return now + (f[0] && f[1] ? " This order is fair for *both* lists." : x === y ? " For the other list it is not fair." : "");
};

// ---- pieces of a word
export const times = (w, u) => { const c = [1, ...range(u.length).map(() => 0)]; for (const x of w) for (let j = u.length; j; j--) if (u[j - 1] === x) c[j] += c[j - 1]; return c[u.length]; };
export const words = (k, letters = "ab") => (k ? words(k - 1, letters).flatMap((w) => [...letters].map((x) => w + x)) : [""]);
/** The first length at which two words differ, or 0. */
export const parts = (u, v, most = 8) => range(most).map((i) => i + 1).find((k) => words(k).some((p) => times(u, p) !== times(v, p))) ?? 0;
export const other = (w) => [...w].map((x) => (x === "a" ? "b" : "a")).join("");
export const turn = (k) => (k ? turn(k - 1) + other(turn(k - 1)) : "a");

// ---- exchanges
export const swaps = [
  ["aabbba", "baaabb"],
  ["aabbbaba", "babaaabb"],
  ["aabbbbaa", "bbaaaabb"],
];
export const exchange = (w, i) => w.slice(0, i) + w[i + 1] + w[i] + w.slice(i + 2);
export const saysSwap = (w, [from, to], steps) => {
  const n = times(w, "ab"), d = n - times(from, "ab");
  if (w === to) return `This is the word. You needed ${steps} exchange${steps === 1 ? "" : "s"}.`;
  return `There are $${n}$ pairs with $a$ before $b$, ${d === 0 ? "as many as at the beginning" : `one ${d > 0 ? "more" : "fewer"} than at the beginning`}.`;
};
/** Whether the exchange at i may be made: two different letters, and the balance stays within one. */
export const allowed = (w, i, from) => w[i] !== w[i + 1] && Math.abs(times(exchange(w, i), "ab") - times(from, "ab")) <= 1;

// ---- two words side by side
export const saysLedger = (u, v) => {
  if (u === v) return "The two words are equal.";
  const k = parts(u, v, 4);
  if (k === 1) return "They do not even have the same letters.";
  return k ? `They agree up to length $${k - 1}$ and differ at length $${k}$.` : "They are different, and they agree up to length $4$.";
};

// ---- groups: motions of a polygon with n corners, as [turn, turned over]
export const polygons = [3, 4, 6, 8];
const mod = (a, n) => ((a % n) + n) % n;
/** First x, then y. A motion takes the corner i to r + i, or to r − i if it turns over. */
export const then_ = (n, [r, s], [q, t]) => [mod(t ? q - r : q + r, n), s ^ t];
export const inverse = (n, [r, s]) => (s ? [r, 1] : [mod(-r, n), 0]);
export const elements = (n) => [0, 1].flatMap((s) => range(n).map((r) => [r, s]));
export const same = (g, h) => g[0] === h[0] && g[1] === h[1];
export const rounds = (n, x, y, zs) => { const out = [[x, y]]; for (const z of zs) { const [u, v] = out.at(-1); out.push([then_(n, then_(n, u, z), v), then_(n, then_(n, v, z), u)]); } return out; };
export const saysRounds = (n, list) => {
  const k = list.findIndex(([u, v]) => same(u, v));
  if (k === 0) return "Choose two different motions for $x$ and $y$.";
  if (k > 0) return `The two sides are equal from round $${k}$ on.`;
  return `After $${list.length - 1}$ rounds the two sides are still different.`;
};

// ---- words with inverses: capitals undo. The expression up to a length, as a Map from products to numbers
export const series = (w, most, letters = "ab") => {
  let e = new Map([["", 1]]);
  for (const c of w) {
    const x = c.toLowerCase(), undo = c !== x, out = new Map(e);
    for (const [m, n] of e) for (let j = 1; m.length + j <= most && (undo || j === 1); j++) { const t = m + x.repeat(j); out.set(t, (out.get(t) ?? 0) + (undo && j % 2 ? -n : n)); }
    e = out;
  }
  return new Map([...e].filter(([, n]) => n));
};
export const reduce = (w) => { const out = []; for (const c of w) out.length && out.at(-1) !== c && out.at(-1).toLowerCase() === c.toLowerCase() ? out.pop() : out.push(c); return out.join(""); };
export const depth = (w, most) => { const l = [...series(w, most).keys()].filter(Boolean).map((m) => m.length); return l.length ? Math.min(...l) : 0; };
export const shown = (w) => [...w].map((c) => (c === c.toLowerCase() ? c : `${c.toLowerCase()}^{-1}`)).join("\\,");
/** The products of the smallest length, as a formula. */
export const lowest = (w, d) => [...series(w, d)].filter(([m]) => m.length === d).sort(([a], [b]) => (a < b ? -1 : 1)).map(([m, n], i) => `${n < 0 ? "-" : i ? "+" : ""}${Math.abs(n) === 1 ? "" : Math.abs(n)}${m}`).join(" ");
export const saysDepth = (w) => {
  if (!w) return "The word is empty. Nothing is to be seen.";
  const d = depth(w, 6);
  return d ? `Depth $${d}$${d === 3 ? (w.length === 8 ? ", with eight letters, as short as possible" : `, with ${w.length} letters`) : ""}.` : "Up to length $6$ nothing can be seen.";
};

// ---- the clock
export const primes = [2, 3, 5];
export const binom = (n, j) => range(j).reduce((c, i) => (c * (n - i)) / (i + 1), 1);
export const clock = (n, p, k) => range(k).map((j) => binom(n, j + 1) % p);
export const saysClock = (n, p, k) => {
  const l = clock(n, p, k), first = l.findIndex(Boolean);
  if (first >= 0) return `After $${n}$ press${n === 1 ? "" : "es"} one can still see something, first at length $${first + 1}$.`;
  const least = range(n).map((i) => i + 1).find((m) => !clock(m, p, k).some(Boolean));
  return least === n ? `After $${n}$ presses everything looks as at the beginning. No smaller number does this.` : `Everything looks as at the beginning, but this was already so after $${least}$ presses.`;
};
